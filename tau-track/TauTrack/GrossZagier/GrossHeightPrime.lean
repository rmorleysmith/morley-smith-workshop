import TauTrack.GrossZagier.Orders11
import TauTrack.GrossZagier.Brandt11
import TauTrack.GrossZagier.GrossPoints11
import TauTrack.GrossZagier.Orders37
import TauTrack.GrossZagier.Brandt37
import TauTrack.GrossZagier.GrossPoints37
import TauTrack.GrossZagier.GrossGenus
import TauTrack.GrossZagier.GrossTraceLocal
import TauCeti.NumberTheory.QuadraticForm.Global.Quaternary
import TauCeti.NumberTheory.QuadraticForm.Global.Ternary.Basic
import TauCeti.NumberTheory.QuadraticForm.Global.Localization
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.NumberTheory.Padics.Hensel

/-!
# Gross Proposition 6.4 for `N = 11` and `N = 37`

This file proves Gross (1987), Proposition 6.4 for `N = 11` and `N = 37`:
for every negative fundamental discriminant `D < 0` with `χ_D(N) = -1`, the height-pairing
modular form `grossTheta11` (resp. `grossTheta`) at Gross's point `c_D` has `q^m`-coefficients
equal to `GrossTraceLocal.grossTraceRHS N hD_fund m` for all `m : ℕ`.
-/

namespace TauTrack.GrossZagier.GrossHeightPrime

open TauCeti IsDedekindDomain NumberField NumberField.InfinitePlace
open scoped NumberField TensorProduct

/-! ## Section 1: Embedding `ℚ(√D)` into `B₁₁` and `B₃₇` via Hasse–Minkowski -/

section Embedding

attribute [local instance 10000] IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion

open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossZagier (B11 B37 nrd)

private lemma isSquare_zmod_of_legendreSym_eq_one {p : ℕ} [Fact p.Prime] {a : ℤ}
    (h : legendreSym p a = 1) : ∃ x : ZMod p, x ^ 2 = (a : ZMod p) ∧ x ≠ 0 := by
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    have hz : legendreSym p a = 0 := (legendreSym.eq_zero_iff p a).mpr h0
    rw [hz] at h
    norm_num at h
  obtain ⟨x, hx⟩ := (legendreSym.eq_one_iff p ha0).mp h
  refine ⟨x, by rw [sq, ← hx], ?_⟩
  rintro rfl
  rw [zero_mul] at hx
  exact ha0 hx

private lemma padic_exists_sq_add_const_eq_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (c : ℤ) (a : ZMod p) (ha : a ^ 2 + (c : ZMod p) = 0) (ha0 : a ≠ 0) :
    ∃ t : ℚ_[p], t ^ 2 + (c : ℚ_[p]) = 0 := by
  let a₀ : ℤ_[p] := (a.val : ℤ_[p])
  let F : Polynomial ℤ_[p] := Polynomial.X ^ 2 + Polynomial.C (c : ℤ_[p])
  have hmod : (p : ℤ) ∣ (a.val : ℤ) ^ 2 + c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa [ZMod.natCast_zmod_val] using ha
  obtain ⟨k, hk⟩ := hmod
  have hfa_int : F.eval a₀ = ((p : ℤ_[p]) * (k : ℤ_[p])) := by
    simp only [F, a₀, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    have hk' : ((a.val : ℤ_[p]) ^ 2 + (c : ℤ_[p])) = (p : ℤ_[p]) * (k : ℤ_[p]) := by
      exact_mod_cast hk
    simpa using hk'
  have hnormF : ‖F.eval a₀‖ < ‖F.derivative.eval a₀‖ ^ 2 := by
    have hderiv : F.derivative.eval a₀ = 2 * a₀ := by
      simp [F]
      norm_num
    rw [hderiv, hfa_int]
    have hp_prime : p.Prime := Fact.out
    have hp_gt : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp_prime.one_lt
    have h2_norm : ‖(2 : ℤ_[p])‖ = 1 := by
      rw [show (2 : ℤ_[p]) = ((2 : ℤ) : ℤ_[p]) by norm_num, PadicInt.norm_intCast_eq_one_iff]
      have hndvd : ¬ (p : ℤ) ∣ 2 := fun hdvd ↦ by
        have h2 : p ∣ 2 := Int.natCast_dvd.mp hdvd
        have := Nat.le_of_dvd (by norm_num) h2
        have := hp_prime.two_le
        omega
      exact ((Nat.prime_iff_prime_int.mp hp_prime).coprime_iff_not_dvd.mpr hndvd).symm
    have ha_norm : ‖a₀‖ = 1 := by
      rw [show a₀ = ((a.val : ℤ) : ℤ_[p]) by simp [a₀], PadicInt.norm_intCast_eq_one_iff]
      have hndvd : ¬ (p : ℤ) ∣ (a.val : ℤ) := fun hdvd ↦ by
        have hp_dvd : p ∣ a.val := Int.natCast_dvd.mp hdvd
        have ha_z : a = 0 := by
          rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_zero_iff]
          exact hp_dvd
        exact ha0 ha_z
      exact ((Nat.prime_iff_prime_int.mp hp_prime).coprime_iff_not_dvd.mpr hndvd).symm
    rw [norm_mul, norm_mul, h2_norm, ha_norm, one_mul, one_pow, PadicInt.norm_p]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _))
      (inv_lt_one_of_one_lt₀ hp_gt)
  obtain ⟨z, hz, _⟩ := hensels_lemma hnormF
  refine ⟨(z : ℚ_[p]), ?_⟩
  have hz' := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hz
  simpa [F] using hz'

private lemma padic2_exists_sq_add_const_eq_zero (c : ℤ) (hc : 8 ∣ 1 + c) :
    ∃ t : ℚ_[2], t ^ 2 + (c : ℚ_[2]) = 0 := by
  let F : Polynomial ℤ_[2] := Polynomial.X ^ 2 + Polynomial.C (c : ℤ_[2])
  obtain ⟨k, hk⟩ := hc
  have hFa : F.eval 1 = ((8 * k : ℤ) : ℤ_[2]) := by
    simp only [F, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      Polynomial.eval_C]
    rw [← Int.cast_one, ← Int.cast_add, hk]
  have hderiv : F.derivative.eval 1 = (2 : ℤ_[2]) := by
    simp [F]
    norm_num
  have hnormF : ‖F.eval 1‖ < ‖F.derivative.eval 1‖ ^ 2 := by
    rw [hFa, hderiv]
    have h2 : ‖(2 : ℤ_[2])‖ = (1 / 2 : ℝ) := by
      simpa using PadicInt.norm_p (p := 2)
    have h8 : ‖((8 : ℤ) : ℤ_[2])‖ = (1 / 8 : ℝ) := by
      have : ((8 : ℤ) : ℤ_[2]) = (2 : ℤ_[2]) ^ 3 := by norm_num
      rw [this, norm_pow, h2]
      norm_num
    have hmul : ‖((8 * k : ℤ) : ℤ_[2])‖ ≤ (1 / 8 : ℝ) := by
      rw [Int.cast_mul, norm_mul, h8]
      exact mul_le_of_le_one_right (by norm_num) (PadicInt.norm_le_one _)
    rw [h2]
    linarith
  obtain ⟨z, hz, _⟩ := hensels_lemma hnormF
  refine ⟨(z : ℚ_[2]), ?_⟩
  have hz' := congrArg ((↑) : ℤ_[2] → ℚ_[2]) hz
  simpa [F] using hz'

private lemma not_anisotropic_weightedSumSquares_rat_of_padic_zero {n : ℕ} (a : Fin n → ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) (ℓ : Nat.Primes)
    (hv : (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v) = ℓ)
    (x : Fin n → ℚ_[ℓ]) (hx0 : x ≠ 0)
    (hx : (QuadraticMap.weightedSumSquares ℚ_[ℓ] fun i ↦ algebraMap ℚ ℚ_[ℓ] (a i)) x = 0) :
    ¬ (_root_.QuadraticForm.atFinitePlace (QuadraticMap.weightedSumSquares ℚ a) v).Anisotropic := by
  have he : (_root_.QuadraticForm.atFinitePlace (QuadraticMap.weightedSumSquares ℚ a) v).IsometryEquiv
      (QuadraticMap.weightedSumSquares (v.adicCompletion ℚ) fun i ↦
        algebraMap ℚ (v.adicCompletion ℚ) (a i)) :=
    _root_.QuadraticForm.atFinitePlaceWeightedSumSquares v a
  let e : v.adicCompletion ℚ ≃+* ℚ_[ℓ] :=
    (hv ▸ (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv)
  intro hani
  let y : v.FiniteScalarExtension (V := Fin n → ℚ) := he.symm (fun i ↦ e.symm (x i))
  have hy0 : y ≠ 0 := by
    intro h0
    apply hx0
    funext i
    have h1 : (fun j ↦ e.symm (x j)) = 0 := by
      have := congrArg he h0
      simpa [y] using this
    exact e.symm.injective (by simpa using congrFun h1 i)
  have hy : _root_.QuadraticForm.atFinitePlace (QuadraticMap.weightedSumSquares ℚ a) v y = 0 := by
    have hy1 : he y = fun i ↦ e.symm (x i) := he.apply_symm_apply _
    have hmap : (QuadraticMap.weightedSumSquares (v.adicCompletion ℚ) fun i ↦
        algebraMap ℚ (v.adicCompletion ℚ) (a i)) (fun i ↦ e.symm (x i)) =
        e.symm ((QuadraticMap.weightedSumSquares ℚ_[ℓ] fun i ↦ algebraMap ℚ ℚ_[ℓ] (a i)) x) := by
      simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, map_sum, map_mul, eq_ratCast]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_ratCast]
    rw [← he.map_app y, hy1, hmap, hx, map_zero]
  exact hy0 (hani y hy)

private lemma not_anisotropic_subform_three_of_hilbert {a : Fin 4 → ℚ}
    (v : HeightOneSpectrum (𝓞 ℚ)) (u₁ u₂ : ℚˣ)
    (h2 : a 2 = -(u₁ : ℚ) * a 1) (h3 : a 3 = -(u₂ : ℚ) * a 1)
    (hhilb : TauCeti.hilbertSymbol (v.unitAtFinitePlace u₁) (v.unitAtFinitePlace u₂) = 1) :
    ¬ (_root_.QuadraticForm.atFinitePlace (QuadraticMap.weightedSumSquares ℚ a) v).Anisotropic := by
  have h3not := (_root_.QuadraticForm.not_anisotropic_atFinitePlace_weightedSumSquares_one_neg_neg_iff_hilbertSymbol_eq_one
    v u₁ u₂).mpr hhilb
  have he3 : (_root_.QuadraticForm.atFinitePlace
      (QuadraticMap.weightedSumSquares ℚ ![1, -(u₁ : ℚ), -(u₂ : ℚ)]) v).IsometryEquiv
      (QuadraticMap.weightedSumSquares (v.adicCompletion ℚ) fun i ↦
        algebraMap ℚ (v.adicCompletion ℚ) (![1, -(u₁ : ℚ), -(u₂ : ℚ)] i)) :=
    _root_.QuadraticForm.atFinitePlaceWeightedSumSquares v ![1, -(u₁ : ℚ), -(u₂ : ℚ)]
  rw [QuadraticMap.Equivalent.anisotropic_iff ⟨he3⟩] at h3not
  obtain ⟨y, hy0, hy⟩ := (QuadraticMap.not_anisotropic_iff_exists _).mp h3not
  have he4 : (_root_.QuadraticForm.atFinitePlace (QuadraticMap.weightedSumSquares ℚ a) v).IsometryEquiv
      (QuadraticMap.weightedSumSquares (v.adicCompletion ℚ) fun i ↦
        algebraMap ℚ (v.adicCompletion ℚ) (a i)) :=
    _root_.QuadraticForm.atFinitePlaceWeightedSumSquares v a
  intro hani
  let x : Fin 4 → v.adicCompletion ℚ := ![0, y 0, y 1, y 2]
  have hx0 : x ≠ 0 := by
    intro hx0
    apply hy0
    funext i
    fin_cases i
    · exact congrFun hx0 1
    · exact congrFun hx0 2
    · exact congrFun hx0 3
  have hx : _root_.QuadraticForm.atFinitePlace (QuadraticMap.weightedSumSquares ℚ a) v (he4.symm x) = 0 := by
    rw [← he4.map_app (he4.symm x), he4.apply_symm_apply]
    have hsum : (QuadraticMap.weightedSumSquares (v.adicCompletion ℚ) fun i ↦
        algebraMap ℚ (v.adicCompletion ℚ) (a i)) x =
        algebraMap ℚ (v.adicCompletion ℚ) (a 1) *
          (QuadraticMap.weightedSumSquares (v.adicCompletion ℚ) fun i ↦
            algebraMap ℚ (v.adicCompletion ℚ) (![1, -(u₁ : ℚ), -(u₂ : ℚ)] i)) y := by
      simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, Fin.sum_univ_three, x,
        h2, h3]
      ring
    rw [hsum, hy, mul_zero]
  have hne : he4.symm x ≠ 0 := fun h ↦ hx0 (by simpa using congrArg he4 h)
  exact hne (hani (he4.symm x) hx)

private lemma chiD_eval_eq_legendreSym {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hchi : chiD hD_fund p = -1) : legendreSym p D = -1 := by
  have h1 : (chiD hD_fund p : ℂ) = ((legendreSym p D : ℤ) : ℂ) := by
    rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
    have hkr := TauCeti.Multiquadratic.fundamentalDiscriminantChar_natCast_eq_legendreSym
      hD_fund hp2
    simp only [Int.cast_natCast] at hkr
    rw [hkr]
  rw [hchi] at h1
  exact_mod_cast h1.symm

private lemma rat_valuation_int_eq_one (ℓ : Nat.Primes) {n : ℤ} (hn0 : n ≠ 0)
    (hndvd : ¬ ((ℓ : ℕ) : ℤ) ∣ n) :
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ℓ).valuation ℚ (n : ℚ) = 1 := by
  rw [Rat.HeightOneSpectrum.valuation_eq_one_iff_padicValRat_eq_zero _ (Int.cast_ne_zero.mpr hn0),
    Equiv.apply_symm_apply, padicValRat.of_int]
  simp only [padicValInt, Nat.cast_eq_zero]
  exact Nat.multiplicity_eq_zero_iff.mpr
    (Or.inr (Or.inr fun hdvd ↦ hndvd (Int.ofNat_dvd_left.mpr hdvd)))

/-- For any `D < 0` fundamental with `χ_D(11) = -1`, there exists pure imaginary `δ : B11`
with `δ.re = 0` and `nrd δ = -D`. -/
theorem exists_pure_im_nrd_eq_B11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hchi : chiD hD_fund 11 = -1) :
    ∃ δ : B11, δ.re = 0 ∧ nrd δ = -D := by
  let a : Fin 4 → ℚ := ![(D : ℚ), 1, 11, 11]
  let Q := QuadraticMap.weightedSumSquares ℚ a
  have hloc : QuadraticForm.IsLocallyIsotropic Q := by
    rw [QuadraticForm.isLocallyIsotropic_iff]
    refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨ℓ, rfl⟩ : ∃ ℓ, v = (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ℓ :=
        ⟨Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v,
          ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm_apply_apply v).symm⟩
      by_cases h2 : (ℓ : ℕ) = 2
      · have hℓ2 : ℓ = ⟨2, Nat.prime_two⟩ := Subtype.ext h2
        subst hℓ2
        obtain ⟨t, ht⟩ := padic2_exists_sq_add_const_eq_zero 55 (by norm_num)
        refine not_anisotropic_weightedSumSquares_rat_of_padic_zero a _ ⟨2, Nat.prime_two⟩
          (Equiv.apply_symm_apply _ _) ![0, t, 2, 1] (fun h0 ↦ by simpa using congrFun h0 3) ?_
        simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, a, smul_eq_mul]
        have ht' : t ^ 2 + 55 = 0 := by simpa using ht
        linear_combination ht'
      · by_cases h11 : (ℓ : ℕ) = 11
        · have hℓ11 : ℓ = ⟨11, by decide⟩ := Subtype.ext h11
          subst hℓ11
          have hleg : legendreSym 11 (-D) = 1 := by
            have hD11 := chiD_eval_eq_legendreSym hD_fund (p := 11) (by decide) hchi
            rw [show (-D : ℤ) = (-1) * D by ring, legendreSym.mul, hD11,
              legendreSym.at_neg_one (by decide : (11 : ℕ) ≠ 2)]
            norm_num
          obtain ⟨s, hs, hs0⟩ := isSquare_zmod_of_legendreSym_eq_one hleg
          obtain ⟨t, ht⟩ := padic_exists_sq_add_const_eq_zero 11 (by decide) D s
            (by rw [hs]; push_cast; ring) hs0
          refine not_anisotropic_weightedSumSquares_rat_of_padic_zero a _ ⟨11, by decide⟩
            (Equiv.apply_symm_apply _ _) ![1, t, 0, 0] (fun h0 ↦ by simpa using congrFun h0 0) ?_
          simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, a, smul_eq_mul]
          simpa [sq, add_comm] using ht
        · have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
          let u₁ : ℚˣ := Units.mk0 (-11) (by norm_num)
          let v' : HeightOneSpectrum (𝓞 ℚ) :=
            (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ℓ
          refine not_anisotropic_subform_three_of_hilbert (a := a) v' u₁ u₁
            (by simp [a, u₁]) (by simp [a, u₁]) ?_
          refine TauCeti.hilbertSymbol_unitAtFinitePlace_eq_one ?_ ?_ ?_
          · exact rat_valuation_int_eq_one ℓ (by norm_num) fun hdvd ↦ h2 <|
              ((Nat.prime_dvd_prime_iff_eq ℓ.2 Nat.prime_two).mp (Int.natCast_dvd.mp hdvd))
          · exact rat_valuation_int_eq_one ℓ (by norm_num) fun hdvd ↦ h11 <|
              ((Nat.prime_dvd_prime_iff_eq ℓ.2 (by decide)).mp
                (Int.natCast_dvd.mp (dvd_neg.mp hdvd)))
          · exact rat_valuation_int_eq_one ℓ (by norm_num) fun hdvd ↦ h11 <|
              ((Nat.prime_dvd_prime_iff_eq ℓ.2 (by decide)).mp
                (Int.natCast_dvd.mp (dvd_neg.mp hdvd)))
    · let _ : Algebra ℚ ℝ := (embedding_of_isReal w.property).toAlgebra
      have hDpos : (0 : ℝ) ≤ -D := by exact_mod_cast (by omega : (0 : ℤ) ≤ -D)
      have he := _root_.QuadraticForm.atRealPlaceWeightedSumSquares w a
      let xr : Fin 4 → ℝ := ![1, Real.sqrt (-D), 0, 0]
      have hxr0 : xr ≠ 0 := fun h0 ↦ by simpa [xr] using congrFun h0 0
      have hxr : (QuadraticMap.weightedSumSquares ℝ fun i ↦
          embedding_of_isReal w.property (a i)) xr = 0 := by
        simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, a, xr, smul_eq_mul]
        rw [Real.mul_self_sqrt hDpos]
        ring
      intro hani
      have hz : (_root_.QuadraticForm.atRealPlace Q w) (he.symm xr) = 0 := by
        rw [← he.map_app (he.symm xr), he.apply_symm_apply, hxr]
      exact (fun h ↦ hxr0 (by simpa using congrArg he h)) (hani (he.symm xr) hz)
  have hnot := QuadraticForm.not_anisotropic_of_isLocallyIsotropic_quaternary
    (Module.finrank_fin_fun ℚ (n := 4)) hloc
  obtain ⟨x, hx0, hx⟩ := (QuadraticMap.not_anisotropic_iff_exists Q).mp hnot
  have hx0_ne : x 0 ≠ 0 := by
    intro h0
    simp [Q, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, a, h0, smul_eq_mul] at hx
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    have h3 : x 3 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    exact hx0 (funext fun i ↦ by fin_cases i <;> assumption)
  refine ⟨⟨0, x 1 / x 0, x 2 / x 0, x 3 / x 0⟩, rfl, ?_⟩
  simp only [nrd, zero_pow (by norm_num : 2 ≠ 0), neg_mul, one_mul, sub_neg_eq_add, zero_add,
    div_pow]
  have hx' : (D : ℚ) * x 0 ^ 2 + x 1 ^ 2 + 11 * x 2 ^ 2 + 11 * x 3 ^ 2 = 0 := by
    simp [Q, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, a, smul_eq_mul] at hx
    linear_combination hx
  field_simp [hx0_ne]
  linarith

/-- For any `D < 0` fundamental with `χ_D(37) = -1`, there exists pure imaginary `δ : B37`
with `δ.re = 0` and `nrd δ = -D`. -/
theorem exists_pure_im_nrd_eq_B37 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hchi : chiD hD_fund 37 = -1) :
    ∃ δ : B37, δ.re = 0 ∧ nrd δ = -D := by
  let a : Fin 4 → ℚ := ![(D : ℚ), 2, 37, 74]
  let Q := QuadraticMap.weightedSumSquares ℚ a
  have hloc : QuadraticForm.IsLocallyIsotropic Q := by
    rw [QuadraticForm.isLocallyIsotropic_iff]
    refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨ℓ, rfl⟩ : ∃ ℓ, v = (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ℓ :=
        ⟨Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v,
          ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm_apply_apply v).symm⟩
      by_cases h2 : (ℓ : ℕ) = 2
      · have hℓ2 : ℓ = ⟨2, Nat.prime_two⟩ := Subtype.ext h2
        subst hℓ2
        obtain ⟨t, ht⟩ := padic2_exists_sq_add_const_eq_zero 111 (by norm_num)
        refine not_anisotropic_weightedSumSquares_rat_of_padic_zero a _ ⟨2, Nat.prime_two⟩
          (Equiv.apply_symm_apply _ _) ![0, t, 2, 1] (fun h0 ↦ by simpa using congrFun h0 3) ?_
        simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, a, smul_eq_mul]
        have ht' : t ^ 2 + 111 = 0 := by simpa using ht
        linear_combination 2 * ht'
      · by_cases h37 : (ℓ : ℕ) = 37
        · have hℓ37 : ℓ = ⟨37, by decide⟩ := Subtype.ext h37
          subst hℓ37
          have hleg : legendreSym 37 (-2 * D) = 1 := by
            have hD37 := chiD_eval_eq_legendreSym hD_fund (p := 37) (by decide) hchi
            have h237 : legendreSym 37 2 = -1 := by decide
            have hm1 : legendreSym 37 (-1) = 1 := by decide
            rw [show (-2 * D : ℤ) = (-1) * 2 * D by ring, legendreSym.mul, legendreSym.mul,
              hm1, h237, hD37]
            norm_num
          obtain ⟨s, hs, hs0⟩ := isSquare_zmod_of_legendreSym_eq_one hleg
          obtain ⟨t', ht'⟩ := padic_exists_sq_add_const_eq_zero 37 (by decide) (2 * D) s
            (by rw [hs]; push_cast; ring) hs0
          refine not_anisotropic_weightedSumSquares_rat_of_padic_zero a _ ⟨37, by decide⟩
            (Equiv.apply_symm_apply _ _) ![1, t' / 2, 0, 0] (fun h0 ↦ by simpa using congrFun h0 0) ?_
          simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, a, smul_eq_mul]
          have ht'' : t' ^ 2 + 2 * (D : ℚ_[37]) = 0 := by simpa using ht'
          linear_combination (1 / 2 : ℚ_[37]) * ht''
        · have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
          let u₁ : ℚˣ := Units.mk0 (-37 / 2) (by norm_num)
          let u₂ : ℚˣ := Units.mk0 (-37) (by norm_num)
          let v' : HeightOneSpectrum (𝓞 ℚ) :=
            (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ℓ
          refine not_anisotropic_subform_three_of_hilbert (a := a) v' u₁ u₂
            (by simp [a, u₁]) (by simp [a, u₂]; norm_num) ?_
          refine TauCeti.hilbertSymbol_unitAtFinitePlace_eq_one ?_ ?_ ?_
          · exact rat_valuation_int_eq_one ℓ (by norm_num) fun hdvd ↦ h2 <|
              ((Nat.prime_dvd_prime_iff_eq ℓ.2 Nat.prime_two).mp (Int.natCast_dvd.mp hdvd))
          · simp only [u₁, Units.val_mk0]
            rw [show (-37 : ℚ) / 2 = ((-37 : ℤ) : ℚ) / ((2 : ℤ) : ℚ) by norm_num, map_div₀]
            rw [rat_valuation_int_eq_one ℓ (n := -37) (by norm_num) fun hdvd ↦ h37 <|
              ((Nat.prime_dvd_prime_iff_eq ℓ.2 (by decide : Nat.Prime 37)).mp
                (by simpa using Int.natCast_dvd.mp (dvd_neg.mp hdvd)))]
            rw [rat_valuation_int_eq_one ℓ (n := 2) (by norm_num) fun hdvd ↦ h2 <|
              ((Nat.prime_dvd_prime_iff_eq ℓ.2 Nat.prime_two).mp (Int.natCast_dvd.mp hdvd))]
            simp
          · exact rat_valuation_int_eq_one ℓ (by norm_num) fun hdvd ↦ h37 <|
              ((Nat.prime_dvd_prime_iff_eq ℓ.2 (by decide)).mp
                (Int.natCast_dvd.mp (dvd_neg.mp hdvd)))
    · let _ : Algebra ℚ ℝ := (embedding_of_isReal w.property).toAlgebra
      have hDpos : (0 : ℝ) ≤ (-D : ℝ) / 2 := by
        have : (0 : ℝ) ≤ -D := by exact_mod_cast (by omega : (0 : ℤ) ≤ -D)
        linarith
      have he := _root_.QuadraticForm.atRealPlaceWeightedSumSquares w a
      let xr : Fin 4 → ℝ := ![1, Real.sqrt ((-D : ℝ) / 2), 0, 0]
      have hxr0 : xr ≠ 0 := fun h0 ↦ by simpa [xr] using congrFun h0 0
      have hxr : (QuadraticMap.weightedSumSquares ℝ fun i ↦
          embedding_of_isReal w.property (a i)) xr = 0 := by
        simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, a, xr, smul_eq_mul]
        rw [div_mul_div_comm, Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ -D),
          Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      intro hani
      have hz : (_root_.QuadraticForm.atRealPlace Q w) (he.symm xr) = 0 := by
        rw [← he.map_app (he.symm xr), he.apply_symm_apply, hxr]
      exact (fun h ↦ hxr0 (by simpa using congrArg he h)) (hani (he.symm xr) hz)
  have hnot := QuadraticForm.not_anisotropic_of_isLocallyIsotropic_quaternary
    (Module.finrank_fin_fun ℚ (n := 4)) hloc
  obtain ⟨x, hx0, hx⟩ := (QuadraticMap.not_anisotropic_iff_exists Q).mp hnot
  have hx0_ne : x 0 ≠ 0 := by
    intro h0
    simp [Q, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, a, h0, smul_eq_mul] at hx
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    have h3 : x 3 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    exact hx0 (funext fun i ↦ by fin_cases i <;> assumption)
  refine ⟨⟨0, x 1 / x 0, x 2 / x 0, x 3 / x 0⟩, rfl, ?_⟩
  simp only [nrd, zero_pow (by norm_num : 2 ≠ 0), neg_mul, sub_neg_eq_add, zero_add, div_pow]
  have hx' : (D : ℚ) * x 0 ^ 2 + 2 * x 1 ^ 2 + 37 * x 2 ^ 2 + 74 * x 3 ^ 2 = 0 := by
    simp [Q, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, a, smul_eq_mul] at hx
    linear_combination hx
  field_simp [hx0_ne]
  linarith

end Embedding

/-! ## Section 2: `B₁₁` Ideal Class Completeness (`h(B₁₁) = 2`) -/

section IdealClass11

open TauTrack.GrossZagier (B11 nrd ofCoord basisO1 basisO2 O1 O2 gram1 gram12)

/-- Basis of the connecting left-`O₁`, right-`O₂` ideal `I₁₂ ⊆ O₁` of reduced norm `2`. -/
def basisI12_11 : Fin 4 → B11 :=
  ![⟨2, 0, 0, 0⟩, ⟨1 / 2, 1, -1 / 2, 0⟩, ⟨1, 1 / 2, 0, -1 / 2⟩, ⟨0, 2, 0, 0⟩]

lemma ofCoord_I12_11 (x : Fin 4 → ℤ) :
    ofCoord basisI12_11 x =
      ⟨2 * x 0 + x 1 / 2 + x 2, x 1 + x 2 / 2 + 2 * x 3, -(x 1 / 2), -(x 2 / 2)⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisI12_11] <;> ring

lemma ofCoord_I12_11_injective : Function.Injective (ofCoord basisI12_11) := by
  intro x y h
  have h1 := congrArg QuaternionAlgebra.re h
  have h2 := congrArg QuaternionAlgebra.imI h
  have h3 := congrArg QuaternionAlgebra.imJ h
  have h4 := congrArg QuaternionAlgebra.imK h
  simp only [ofCoord_I12_11] at h1 h2 h3 h4
  have hx1 : x 1 = y 1 := by exact_mod_cast (by linarith : (x 1 : ℚ) = y 1)
  have hx2 : x 2 = y 2 := by exact_mod_cast (by linarith : (x 2 : ℚ) = y 2)
  have hx0 : x 0 = y 0 := by
    have : (x 0 : ℚ) = y 0 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr hx1, (Int.cast_inj (α := ℚ)).mpr hx2]
    exact_mod_cast this
  have hx3 : x 3 = y 3 := by
    have : (x 3 : ℚ) = y 3 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr hx1, (Int.cast_inj (α := ℚ)).mpr hx2]
    exact_mod_cast this
  ext i; fin_cases i <;> assumption

/-- The connecting left-`O₁`, right-`O₂` ideal `I₁₂ ⊆ O₁` of reduced norm `2`. -/
def I12_11 : AddSubgroup B11 where
  carrier := Set.range (ofCoord basisI12_11)
  zero_mem' := ⟨0, by simp [ofCoord_I12_11]⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, by ext <;> simp [ofCoord_I12_11] <;> ring⟩
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-x, by ext <;> simp [ofCoord_I12_11] <;> ring⟩

lemma mem_I12_11 {q : B11} : q ∈ I12_11 ↔ ∃ x, ofCoord basisI12_11 x = q := Iff.rfl

lemma I12_11_le_O1 : I12_11 ≤ O1.toAddSubgroup := by
  rintro _ ⟨x, rfl⟩
  refine ⟨![2 * x 0 + x 1 + x 2, x 1 + x 2 + 2 * x 3, -x 1, -x 2], ?_⟩
  ext <;> simp [TauTrack.GrossZagier.ofCoord_O1, ofCoord_I12_11] <;> ring

private def mulO1I12 (a b : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![a 0 * b 0 - a 1 * b 1 - a 1 * b 3 + a 2 * b 0 + a 2 * b 1 - a 2 * b 3 + a 3 * b 0 + 2 * a 3 * b 2,
    a 0 * b 1 - a 1 * b 2 - 2 * a 2 * b 0 - a 2 * b 2 - a 3 * b 1 - a 3 * b 2 - 2 * a 3 * b 3,
    a 0 * b 2 + a 1 * b 1 + a 2 * b 1 + a 2 * b 2 + 2 * a 2 * b 3 - 2 * a 3 * b 0 - a 3 * b 2,
    a 0 * b 3 + a 1 * b 0 + a 1 * b 2 + a 2 * b 0 - a 2 * b 2 + a 3 * b 0 + 2 * a 3 * b 1 + a 3 * b 2 + a 3 * b 3]

lemma O1_mul_mem_I12_11 {r x : B11} (hr : r ∈ O1) (hx : x ∈ I12_11) : r * x ∈ I12_11 := by
  rcases hr with ⟨a, rfl⟩
  rcases hx with ⟨b, rfl⟩
  refine ⟨mulO1I12 a b, ?_⟩
  ext <;> simp [TauTrack.GrossZagier.ofCoord_O1, ofCoord_I12_11, mulO1I12] <;> ring

lemma nrd_ofCoord_I12_11 (x : Fin 4 → ℤ) :
    nrd (ofCoord basisI12_11 x) =
      ((fun i ↦ (x i : ℚ)) ⬝ᵥ
        Matrix.mulVec (gram12.G.map (Int.cast : ℤ → ℚ)) (fun i ↦ (x i : ℚ))) := by
  simp [nrd, ofCoord_I12_11, gram12, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

lemma nrd_I12_11_even {x : B11} (hx : x ∈ I12_11) :
    ∃ k : ℤ, nrd x = 2 * k := by
  rcases hx with ⟨v, rfl⟩
  rw [nrd_ofCoord_I12_11]
  refine ⟨2 * v 0 ^ 2 + 2 * v 1 ^ 2 + 2 * v 2 ^ 2 + 2 * v 3 ^ 2 +
    v 0 * v 1 + 2 * v 0 * v 2 + v 1 * v 2 + 2 * v 1 * v 3 + v 2 * v 3, ?_⟩
  simp [gram12, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

lemma nrd_I12_11_ne_two {x : B11} (hx : x ∈ I12_11) : nrd x ≠ 2 := by
  rcases hx with ⟨v, rfl⟩
  rw [nrd_ofCoord_I12_11]
  have hpos : ((fun i ↦ (v i : ℚ)) ⬝ᵥ
        Matrix.mulVec (gram12.G.map (Int.cast : ℤ → ℚ)) (fun i ↦ (v i : ℚ))) =
      (4 * (v 0 + v 1 / 4 + v 2 / 2 : ℚ) ^ 2 +
      (15 / 4) * (v 1 + 2 / 15 * v 2 + 8 / 15 * v 3 : ℚ) ^ 2 +
      (44 / 15) * (v 2 + v 3 / 4 : ℚ) ^ 2 + (11 / 4) * (v 3 : ℚ) ^ 2) := by
    simp [gram12, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  rw [hpos]
  intro heq
  have hv3 : v 3 = 0 := by
    have : (11 / 4 : ℚ) * (v 3 : ℚ) ^ 2 ≤ 2 := by
      nlinarith [sq_nonneg (v 0 + v 1 / 4 + v 2 / 2 : ℚ),
        sq_nonneg (v 1 + 2 / 15 * v 2 + 8 / 15 * v 3 : ℚ),
        sq_nonneg (v 2 + v 3 / 4 : ℚ)]
    have hsq : v 3 ^ 2 ≤ 0 := by
      have : (v 3 : ℚ) ^ 2 < 1 := by linarith
      have : v 3 ^ 2 < 1 := by exact_mod_cast this
      omega
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  have hv2 : v 2 = 0 := by
    rw [hv3] at heq
    have : (44 / 15 : ℚ) * (v 2 + 0 / 4 : ℚ) ^ 2 ≤ 2 := by
      nlinarith [sq_nonneg (v 0 + v 1 / 4 + v 2 / 2 : ℚ),
        sq_nonneg (v 1 + 2 / 15 * v 2 + 8 / 15 * 0 : ℚ)]
    have hsq : v 2 ^ 2 ≤ 0 := by
      have : (v 2 : ℚ) ^ 2 < 1 := by linarith
      have : v 2 ^ 2 < 1 := by exact_mod_cast this
      omega
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  have hv1 : v 1 = 0 := by
    rw [hv3, hv2] at heq
    have : (15 / 4 : ℚ) * (v 1 : ℚ) ^ 2 ≤ 2 := by
      nlinarith [sq_nonneg (v 0 + v 1 / 4 + 0 : ℚ)]
    have hsq : v 1 ^ 2 ≤ 0 := by
      have : (v 1 : ℚ) ^ 2 < 1 := by linarith
      have : v 1 ^ 2 < 1 := by exact_mod_cast this
      omega
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  have hv0 : v 0 = 0 := by
    rw [hv3, hv2, hv1] at heq
    have : (4 : ℚ) * (v 0 : ℚ) ^ 2 = 2 := by simpa using heq
    have hsq : v 0 ^ 2 ≤ 0 := by
      have : (v 0 : ℚ) ^ 2 < 1 := by linarith
      have : v 0 ^ 2 < 1 := by exact_mod_cast this
      omega
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  rw [hv0, hv1, hv2, hv3] at heq
  norm_num at heq

/-! ### Minkowski's bound for left `O₁`-ideals -/

private noncomputable def T11 (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![v 0 + v 2 / 2, v 1 + v 3 / 2, (Real.sqrt 11 / 2) * v 2, (Real.sqrt 11 / 2) * v 3]

private noncomputable def T11Lin : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := T11
  map_add' u v := by
    ext i; fin_cases i <;> simp [T11] <;> ring
  map_smul' c v := by
    ext i; fin_cases i <;> simp [T11] <;> ring
  invFun w := ![w 0 - w 2 / Real.sqrt 11, w 1 - w 3 / Real.sqrt 11,
    (2 / Real.sqrt 11) * w 2, (2 / Real.sqrt 11) * w 3]
  left_inv v := by
    have hs : Real.sqrt 11 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    ext i; fin_cases i <;> simp [T11] <;> field_simp [hs] <;> ring
  right_inv w := by
    have hs : Real.sqrt 11 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    ext i; fin_cases i <;> simp [T11] <;> field_simp [hs] <;> ring

private lemma sum_sq_T11 (v : Fin 4 → ℤ) :
    ∑ i : Fin 4, T11 (fun j ↦ (v j : ℝ)) i ^ 2 = (nrd (ofCoord basisO1 v) : ℝ) := by
  simp only [Fin.sum_univ_four, T11, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    nrd, TauTrack.GrossZagier.ofCoord_O1]
  push_cast
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  nlinarith [h11]

private lemma det_T11_basis :
    |(Matrix.of (fun i : Fin 4 ↦ T11 (Pi.single i 1))).det| = 11 / 4 := by
  have hmat : Matrix.of (fun i : Fin 4 ↦ T11 (Pi.single i 1)) =
      !![1, 0, 0, 0; 0, 1, 0, 0; 1/2, 0, Real.sqrt 11 / 2, 0; 0, 1/2, 0, Real.sqrt 11 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T11]
  have hdet : (Matrix.of (fun i : Fin 4 ↦ T11 (Pi.single i 1))).det = (11 / 4 : ℝ) := by
    rw [hmat, ← Matrix.det_transpose]
    have htri : (Matrix.transpose (!![(1 : ℝ), 0, 0, 0; 0, 1, 0, 0;
        1 / 2, 0, Real.sqrt 11 / 2, 0; 0, 1 / 2, 0, Real.sqrt 11 / 2] :
        Matrix (Fin 4) (Fin 4) ℝ)).BlockTriangular id := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    rw [Matrix.det_of_isUpperTriangular htri]
    simp only [Fin.prod_univ_four, Fin.isValue, Matrix.transpose_apply]
    have h11 : Real.sqrt 11 * Real.sqrt 11 = 11 := Real.mul_self_sqrt (by norm_num)
    calc (1 : ℝ) * 1 * (Real.sqrt 11 / 2) * (Real.sqrt 11 / 2)
        = (Real.sqrt 11 * Real.sqrt 11) / 4 := by ring
      _ = 11 / 4 := by rw [h11]
  rw [hdet, abs_of_nonneg (by norm_num)]

private lemma card_left_ideal_mat2_ne (p : ℕ) [Fact p.Prime]
    (J : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (hJ : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod p), ∀ B ∈ J, A * B ∈ J) :
    Nat.card J ≠ p := by
  intro hcard
  have : Fintype J := Fintype.ofFinite J
  rw [Nat.card_eq_fintype_card] at hcard
  have h1 : 1 < Fintype.card J := by rw [hcard]; exact (Fact.out : Nat.Prime p).one_lt
  obtain ⟨B, hBJ, hB0⟩ : ∃ B ∈ J, B ≠ 0 := by
    by_contra h
    push Not at h
    have : Subsingleton J := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      simp only [Subtype.ext_iff]; rw [h a ha, h b hb]⟩
    have : Fintype.card J ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    omega
  have hne : ∃ i₀ j₀ : Fin 2, B i₀ j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hB0 (Matrix.ext fun i j ↦ h i j)
  obtain ⟨i₀, j₀, hBij⟩ := hne
  let E0 : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.single 0 i₀ 1
  let E1 : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.single 1 i₀ 1
  have h0J : E0 * B ∈ J := hJ E0 B hBJ
  have h1J : E1 * B ∈ J := hJ E1 B hBJ
  have h_inj : Function.Injective (fun (c : ZMod p × ZMod p) ↦
      ((c.1 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) * (E0 * B) +
       (c.2 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) * (E1 * B))) := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ heq
    have he0 := congrArg (fun M ↦ M 0 j₀) heq
    have he1 := congrArg (fun M ↦ M 1 j₀) heq
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, E0, E1, Matrix.single, Fin.sum_univ_two] at he0 he1
    fin_cases i₀ <;> simp_all
  have hmem : ∀ (c : ZMod p × ZMod p),
      (c.1 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) * (E0 * B) +
      (c.2 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) * (E1 * B) ∈ J := fun c ↦
    J.add_mem (hJ _ _ h0J) (hJ _ _ h1J)
  have hle : Fintype.card (ZMod p × ZMod p) ≤ Fintype.card J := by
    refine Fintype.card_le_of_injective
      (fun c ↦ ⟨_, hmem c⟩) fun c1 c2 h ↦ h_inj (congrArg Subtype.val h)
  rw [Fintype.card_prod, ZMod.card, hcard] at hle
  nlinarith [(Fact.out : Nat.Prime p).two_le]

private def mulO1Mod (p : ℕ) (x y : Fin 4 → ZMod p) : Fin 4 → ZMod p :=
  fun i ↦ (TauTrack.GrossZagier.mulO1 (fun j ↦ (x j).val) (fun j ↦ (y j).val) i : ZMod p)

private lemma mulO1Mod_cast (p : ℕ) [NeZero p] (x y : Fin 4 → ℤ) (i : Fin 4) :
    (TauTrack.GrossZagier.mulO1 x y i : ZMod p) =
      mulO1Mod p (fun j ↦ (x j : ZMod p)) (fun j ↦ (y j : ZMod p)) i := by
  simp only [mulO1Mod, TauTrack.GrossZagier.mulO1]
  fin_cases i <;> simp

private def mat2BasisOfO1 (p : ℕ) (inv2 a b : ZMod p) :
    Fin 4 → Matrix (Fin 2) (Fin 2) (ZMod p) :=
  let M0 : Matrix (Fin 2) (Fin 2) (ZMod p) := 1
  let Mi : Matrix (Fin 2) (Fin 2) (ZMod p) := !![a, b; 11 * b, -a]
  let Mj : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 1; -11, 0]
  ![M0, Mi, inv2 • (M0 + Mj), inv2 • (Mi + Mi * Mj)]

private def o1ModToMat2 (p : ℕ) (inv2 a b : ZMod p) :
    (Fin 4 → ZMod p) →+ Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun x := ∑ i : Fin 4, x i • mat2BasisOfO1 p inv2 a b i
  map_zero' := by simp
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]

private lemma mulO1Mod_add_right (p : ℕ) [NeZero p] (x y₁ y₂ : Fin 4 → ZMod p) :
    mulO1Mod p x (y₁ + y₂) = mulO1Mod p x y₁ + mulO1Mod p x y₂ := by
  ext i
  simp only [Pi.add_apply, mulO1Mod, TauTrack.GrossZagier.mulO1]
  fin_cases i <;> dsimp <;> push_cast <;> simp only [ZMod.natCast_zmod_val] <;> ring

private lemma mulO1Mod_nsmul_right (p : ℕ) [NeZero p] (c : ℕ) (x y : Fin 4 → ZMod p) :
    mulO1Mod p x (c • y) = c • mulO1Mod p x y := by
  induction c with
  | zero => ext i; fin_cases i <;> simp [mulO1Mod, TauTrack.GrossZagier.mulO1]
  | succ c ih => rw [succ_nsmul, mulO1Mod_add_right, ih, succ_nsmul]

private lemma o1Mod_card_ne_of_mat2 (p : ℕ) [Fact p.Prime] (inv2 a b : ZMod p)
    (hinj : Function.Injective (o1ModToMat2 p inv2 a b))
    (hmul : ∀ i j : Fin 4, o1ModToMat2 p inv2 a b (mulO1Mod p (Pi.single i 1) (Pi.single j 1)) =
      mat2BasisOfO1 p inv2 a b i * mat2BasisOfO1 p inv2 a b j)
    (S : AddSubgroup (Fin 4 → ZMod p))
    (hS : ∀ g : Fin 4, ∀ x ∈ S, mulO1Mod p (Pi.single g 1) x ∈ S) :
    Nat.card S ≠ p := by
  have hsurj : Function.Surjective (o1ModToMat2 p inv2 a b) := by
    refine (Fintype.bijective_iff_injective_and_card (o1ModToMat2 p inv2 a b)).mpr ⟨hinj, ?_⟩ |>.2
    have h1 : Fintype.card (Fin 4 → ZMod p) = p ^ 4 := by simp [ZMod.card]
    have h2 : Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod p)) = p ^ 4 := by
      have : Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod p)) =
          Fintype.card (Fin 2 → Fin 2 → ZMod p) :=
        Fintype.card_congr (Equiv.refl _)
      rw [this]; simp [ZMod.card]; ring
    rw [h1, h2]
  have hbasis : ∀ i : Fin 4, o1ModToMat2 p inv2 a b (Pi.single i 1) = mat2BasisOfO1 p inv2 a b i := by
    intro i; simp [o1ModToMat2, Pi.single_apply]
  have hmul_basis_right : ∀ i : Fin 4, ∀ y : Fin 4 → ZMod p,
      o1ModToMat2 p inv2 a b (mulO1Mod p (Pi.single i 1) y) =
        mat2BasisOfO1 p inv2 a b i * o1ModToMat2 p inv2 a b y := by
    intro i y
    have hy : y = ∑ j : Fin 4, (y j).val • Pi.single j (1 : ZMod p) := by
      ext k
      rw [Finset.sum_apply, Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (by simp)]
      simp [nsmul_eq_mul]
    conv_lhs => rw [hy]
    have hsum : mulO1Mod p (Pi.single i 1) (∑ j : Fin 4, (y j).val • Pi.single j 1) =
        ∑ j : Fin 4, (y j).val • mulO1Mod p (Pi.single i 1) (Pi.single j 1) := by
      simp only [Fin.sum_univ_four, mulO1Mod_add_right, mulO1Mod_nsmul_right]
    rw [hsum, map_sum]
    conv_rhs => rw [hy, map_sum, Finset.mul_sum]
    congr 1; ext j
    simp only [map_nsmul, hmul, hbasis, mul_smul_comm]
  let J : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p)) := S.map (o1ModToMat2 p inv2 a b)
  have hJ : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod p), ∀ B ∈ J, A * B ∈ J := by
    rintro A _ ⟨x, hxS, rfl⟩
    obtain ⟨g, rfl⟩ := hsurj A
    have hg : g = ∑ i : Fin 4, (g i).val • Pi.single i (1 : ZMod p) := by
      ext k
      rw [Finset.sum_apply, Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (by simp)]
      simp [nsmul_eq_mul]
    rw [hg, map_sum]
    simp only [map_nsmul, hbasis, Finset.sum_mul, smul_mul_assoc]
    refine J.sum_mem fun i _ ↦ J.nsmul_mem ?_ _
    rw [← hmul_basis_right i x]
    exact ⟨mulO1Mod p (Pi.single i 1) x, hS i x hxS, rfl⟩
  have hne := card_left_ideal_mat2_ne p J hJ
  have heq : Nat.card J = Nat.card S :=
    Nat.card_congr (AddSubgroup.equivMapOfInjective S (o1ModToMat2 p inv2 a b) hinj).symm.toEquiv
  rwa [← heq]

private lemma mulO1Mod_single (p : ℕ) [NeZero p] (hp1 : 1 < p) (i j : Fin 4) :
    mulO1Mod p (Pi.single i 1) (Pi.single j 1) =
      fun k ↦ (TauTrack.GrossZagier.mulO1 (Pi.single i 1) (Pi.single j 1) k : ZMod p) := by
  have : Fact (1 < p) := ⟨hp1⟩
  ext k
  simp only [mulO1Mod]
  have hval : ∀ t s : Fin 4,
      (ZMod.val ((Pi.single t (1 : ZMod p) : Fin 4 → ZMod p) s) : ℤ) =
        (Pi.single t (1 : ℤ) : Fin 4 → ℤ) s := by
    intro t s; by_cases hs : s = t
    · subst hs
      have h1 : ZMod.val (1 : ZMod p) = 1 := by
        rw [← Nat.cast_one (R := ZMod p), ZMod.val_natCast, Nat.mod_eq_of_lt hp1]
      simp [h1]
    · simp [hs]
  simp only [hval]

private lemma o1Mod3_hmul (i j : Fin 4) :
    o1ModToMat2 3 2 0 1
        (fun k ↦ (TauTrack.GrossZagier.mulO1 (Pi.single i 1) (Pi.single j 1) k : ZMod 3)) =
      mat2BasisOfO1 3 2 0 1 i * mat2BasisOfO1 3 2 0 1 j := by
  fin_cases i <;> fin_cases j <;>
    (ext r c; fin_cases r <;> fin_cases c <;>
      simp [o1ModToMat2, mat2BasisOfO1, TauTrack.GrossZagier.mulO1, Fin.sum_univ_four] <;> decide)

private lemma o1Mod5_hmul (i j : Fin 4) :
    o1ModToMat2 5 3 0 2
        (fun k ↦ (TauTrack.GrossZagier.mulO1 (Pi.single i 1) (Pi.single j 1) k : ZMod 5)) =
      mat2BasisOfO1 5 3 0 2 i * mat2BasisOfO1 5 3 0 2 j := by
  fin_cases i <;> fin_cases j <;>
    (ext r c; fin_cases r <;> fin_cases c <;>
      simp [o1ModToMat2, mat2BasisOfO1, TauTrack.GrossZagier.mulO1, Fin.sum_univ_four] <;> decide)

private lemma o1Mod7_hmul (i j : Fin 4) :
    o1ModToMat2 7 4 2 2
        (fun k ↦ (TauTrack.GrossZagier.mulO1 (Pi.single i 1) (Pi.single j 1) k : ZMod 7)) =
      mat2BasisOfO1 7 4 2 2 i * mat2BasisOfO1 7 4 2 2 j := by
  fin_cases i <;> fin_cases j <;>
    (ext r c; fin_cases r <;> fin_cases c <;>
      simp [o1ModToMat2, mat2BasisOfO1, TauTrack.GrossZagier.mulO1, Fin.sum_univ_four] <;> decide)

private lemma o1Mod_card_ne_357 (p : ℕ) (hp : p = 3 ∨ p = 5 ∨ p = 7)
    (S : AddSubgroup (Fin 4 → ZMod p))
    (hS : ∀ g : Fin 4, ∀ x ∈ S, mulO1Mod p (Pi.single g 1) x ∈ S) :
    Nat.card S ≠ p := by
  rcases hp with rfl | rfl | rfl
  · refine o1Mod_card_ne_of_mat2 3 2 0 1 (fun x y h ↦ ?_) (fun i j ↦ ?_) S hS
    · have h0 := congrArg (fun M ↦ M 0 0) h
      have h1 := congrArg (fun M ↦ M 0 1) h
      have h2 := congrArg (fun M ↦ M 1 0) h
      have h3 := congrArg (fun M ↦ M 1 1) h
      simp [o1ModToMat2, mat2BasisOfO1, Fin.sum_univ_four] at h0 h1 h2 h3
      ext i; fin_cases i
      · exact (by grind : x 0 = y 0)
      · exact (by grind : x 1 = y 1)
      · exact (by grind : x 2 = y 2)
      · exact (by grind : x 3 = y 3)
    · rw [mulO1Mod_single 3 (by norm_num)]
      exact o1Mod3_hmul i j
  · refine o1Mod_card_ne_of_mat2 5 3 0 2 (fun x y h ↦ ?_) (fun i j ↦ ?_) S hS
    · have h0 := congrArg (fun M ↦ M 0 0) h
      have h1 := congrArg (fun M ↦ M 0 1) h
      have h2 := congrArg (fun M ↦ M 1 0) h
      have h3 := congrArg (fun M ↦ M 1 1) h
      simp [o1ModToMat2, mat2BasisOfO1, Fin.sum_univ_four] at h0 h1 h2 h3
      ext i; fin_cases i <;> first | exact (by grind : x 0 = y 0) | exact (by grind : x 1 = y 1) | exact (by grind : x 2 = y 2) | exact (by grind : x 3 = y 3)
    · rw [mulO1Mod_single 5 (by norm_num)]
      exact o1Mod5_hmul i j
  · have : Fact (Nat.Prime 7) := ⟨by decide⟩
    refine o1Mod_card_ne_of_mat2 7 4 2 2 (fun x y h ↦ ?_) (fun i j ↦ ?_) S hS
    · have h0 := congrArg (fun M ↦ M 0 0) h
      have h1 := congrArg (fun M ↦ M 0 1) h
      have h2 := congrArg (fun M ↦ M 1 0) h
      have h3 := congrArg (fun M ↦ M 1 1) h
      simp [o1ModToMat2, mat2BasisOfO1, Fin.sum_univ_four] at h0 h1 h2 h3
      ext i; fin_cases i <;> first | exact (by grind : x 0 = y 0) | exact (by grind : x 1 = y 1) | exact (by grind : x 2 = y 2) | exact (by grind : x 3 = y 3)
    · rw [mulO1Mod_single 7 (by norm_num)]
      exact o1Mod7_hmul i j

private def L0_mod2 : Finset (Fin 4 → ZMod 2) :=
  {![0, 0, 0, 0], ![0, 1, 1, 1], ![1, 0, 1, 1], ![1, 1, 0, 0]}

private def L1_mod2 : Finset (Fin 4 → ZMod 2) :=
  {![0, 0, 0, 0], ![0, 0, 1, 1], ![1, 1, 0, 1], ![1, 1, 1, 0]}

private def L2_mod2 : Finset (Fin 4 → ZMod 2) :=
  {![0, 0, 0, 0], ![0, 1, 1, 0], ![1, 0, 0, 1], ![1, 1, 1, 1]}

private def mulO1ZMod2 (x y : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  ![x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 1 + x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 + x 2 * y 1 + x 2 * y 3 + x 3 * y 2,
    x 0 * y 2 + x 1 * y 3 + x 2 * y 0 + x 2 * y 2 + x 3 * y 1,
    x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0 + x 3 * y 2]

private lemma mulO1Mod_two_eq (x y : Fin 4 → ZMod 2) : mulO1Mod 2 x y = mulO1ZMod2 x y := by
  revert x y; decide

private lemma o1Mod2_dec_two (v : Fin 4 → ZMod 2) (hv : v ≠ 0) :
    ¬ ∀ g : Fin 4, mulO1ZMod2 (Pi.single g 1) v = 0 ∨ mulO1ZMod2 (Pi.single g 1) v = v := by
  revert v hv; decide

private lemma o1Mod2_dec_eight_ker (c' : Fin 4 → ZMod 2) (hc' : c' ≠ 0) :
    (Finset.univ.filter (fun x : Fin 4 → ZMod 2 ↦ ∑ i : Fin 4, c' i * x i = 0)).card = 8 := by
  revert c' hc'; decide

private lemma o1Mod2_dec_eight_not_closed (c' : Fin 4 → ZMod 2) (hc' : c' ≠ 0) :
    ¬ ∀ x : Fin 4 → ZMod 2, (∑ i : Fin 4, c' i * x i = 0) →
      ∀ g : Fin 4, ∑ i : Fin 4, c' i * mulO1ZMod2 (Pi.single g 1) x i = 0 := by
  revert c' hc'; decide

private def inL0b (x : Fin 4 → ZMod 2) : Bool :=
  (x 0 == 0 && x 1 == 0 && x 2 == 0 && x 3 == 0) ||
  (x 0 == 0 && x 1 == 1 && x 2 == 1 && x 3 == 1) ||
  (x 0 == 1 && x 1 == 0 && x 2 == 1 && x 3 == 1) ||
  (x 0 == 1 && x 1 == 1 && x 2 == 0 && x 3 == 0)

private def inL1b (x : Fin 4 → ZMod 2) : Bool :=
  (x 0 == 0 && x 1 == 0 && x 2 == 0 && x 3 == 0) ||
  (x 0 == 0 && x 1 == 0 && x 2 == 1 && x 3 == 1) ||
  (x 0 == 1 && x 1 == 1 && x 2 == 0 && x 3 == 1) ||
  (x 0 == 1 && x 1 == 1 && x 2 == 1 && x 3 == 0)

private def inL2b (x : Fin 4 → ZMod 2) : Bool :=
  (x 0 == 0 && x 1 == 0 && x 2 == 0 && x 3 == 0) ||
  (x 0 == 0 && x 1 == 1 && x 2 == 1 && x 3 == 0) ||
  (x 0 == 1 && x 1 == 0 && x 2 == 0 && x 3 == 1) ||
  (x 0 == 1 && x 1 == 1 && x 2 == 1 && x 3 == 1)

private def isClosed4b (v' w' : Fin 4 → ZMod 2) : Bool :=
  (List.finRange 4).all fun g ↦
    let mv := mulO1ZMod2 (Pi.single g 1) v'
    let mw := mulO1ZMod2 (Pi.single g 1) w'
    (mv == 0 || mv == v' || mv == w' || mv == v' + w') &&
    (mw == 0 || mw == v' || mw == w' || mw == v' + w')

private lemma o1Mod2_dec_four_cases_bool :
    ∀ v' w' : Fin 4 → ZMod 2,
      (v' != 0 && w' != 0 && w' != v' && isClosed4b v' w') = true →
      ((inL0b v' && inL0b w') || (inL1b v' && inL1b w') || (inL2b v' && inL2b w')) = true := by
  decide

private lemma o1Mod2_dec_four_cases (v' w' : Fin 4 → ZMod 2)
    (hv : v' ≠ 0) (hw : w' ≠ 0) (hwv : w' ≠ v')
    (hc : ∀ g : Fin 4,
      (mulO1ZMod2 (Pi.single g 1) v' = 0 ∨ mulO1ZMod2 (Pi.single g 1) v' = v' ∨
        mulO1ZMod2 (Pi.single g 1) v' = w' ∨ mulO1ZMod2 (Pi.single g 1) v' = v' + w') ∧
      (mulO1ZMod2 (Pi.single g 1) w' = 0 ∨ mulO1ZMod2 (Pi.single g 1) w' = v' ∨
        mulO1ZMod2 (Pi.single g 1) w' = w' ∨ mulO1ZMod2 (Pi.single g 1) w' = v' + w')) :
    (inL0b v' = true ∧ inL0b w' = true) ∨ (inL1b v' = true ∧ inL1b w' = true) ∨
      (inL2b v' = true ∧ inL2b w' = true) := by
  have h1 : (v' != 0 && w' != 0 && w' != v' && isClosed4b v' w') = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, bne_iff_ne, bne_iff_ne, bne_iff_ne]
    refine ⟨⟨⟨hv, hw⟩, hwv⟩, ?_⟩
    unfold isClosed4b
    simp only [List.all_eq_true, List.mem_finRange, Bool.and_eq_true,
      Bool.or_eq_true, beq_iff_eq, true_implies]
    intro g
    rcases hc g with ⟨h1, h2⟩
    exact ⟨by simpa [or_assoc] using h1, by simpa [or_assoc] using h2⟩
  simpa only [Bool.or_eq_true, Bool.and_eq_true, or_assoc] using o1Mod2_dec_four_cases_bool v' w' h1

private lemma o1Mod2_card_ne_two_eight (S : AddSubgroup (Fin 4 → ZMod 2))
    (hS : ∀ g : Fin 4, ∀ x ∈ S, mulO1Mod 2 (Pi.single g 1) x ∈ S) :
    Nat.card S ≠ 2 ∧ Nat.card S ≠ 8 := by
  classical
  let : Fintype S := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card]
  constructor
  · intro hcard
    have hne : ∃ v ∈ S, v ≠ 0 := by
      by_contra h; push Not at h
      have : Fintype.card S ≤ 1 := Fintype.card_le_one_iff.mpr fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        simp only [Subtype.ext_iff]; rw [h a ha, h b hb]
      omega
    obtain ⟨v, hvS, hv0⟩ := hne
    have hsub : ∀ g : Fin 4, mulO1ZMod2 (Pi.single g 1) v = 0 ∨ mulO1ZMod2 (Pi.single g 1) v = v := by
      intro g
      have hm := hS g v hvS
      rw [mulO1Mod_two_eq] at hm
      have hcard2 : ({⟨0, S.zero_mem⟩, ⟨v, hvS⟩} : Finset S).card = 2 := by
        rw [Finset.card_pair]; intro heq; exact hv0 (congrArg Subtype.val heq).symm
      have huniv : ({⟨0, S.zero_mem⟩, ⟨v, hvS⟩} : Finset S) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hcard2, hcard])
      have hmem : (⟨mulO1ZMod2 (Pi.single g 1) v, hm⟩ : S) ∈ ({⟨0, S.zero_mem⟩, ⟨v, hvS⟩} : Finset S) := by
        rw [huniv]; exact Finset.mem_univ _
      simpa [Subtype.ext_iff] using hmem
    exact o1Mod2_dec_two v hv0 hsub
  · intro hcard
    have hq_card : Fintype.card ((Fin 4 → ZMod 2) ⧸ S) = 2 := by
      have h1 : Nat.card S * S.index = Nat.card (Fin 4 → ZMod 2) :=
        AddSubgroup.card_mul_index S
      have h2 : Fintype.card ((Fin 4 → ZMod 2) ⧸ S) = S.index := by
        rw [← Nat.card_eq_fintype_card]; rfl
      have h3 : Nat.card (Fin 4 → ZMod 2) = 16 := by simp [ZMod.card]
      rw [Nat.card_eq_fintype_card, hcard] at h1
      omega
    have hq_hom : ∃ f : (Fin 4 → ZMod 2) →+ ZMod 2, f ≠ 0 ∧ ∀ x ∈ S, f x = 0 := by
      obtain ⟨e, he0⟩ := Fintype.exists_ne_of_one_lt_card
        (by omega : 1 < Fintype.card ((Fin 4 → ZMod 2) ⧸ S)) (0 : (Fin 4 → ZMod 2) ⧸ S)
      let g : ((Fin 4 → ZMod 2) ⧸ S) →+ ZMod 2 :=
        { toFun := fun q ↦ if q = 0 then 0 else 1
          map_zero' := by simp
          map_add' := fun a b ↦ by
            have hmem : ∀ q : (Fin 4 → ZMod 2) ⧸ S, q = 0 ∨ q = e := fun q ↦ by
              have hfin : ({0, e} : Finset _).card = 2 := Finset.card_pair he0.symm
              have hu : ({0, e} : Finset _) = Finset.univ := Finset.eq_univ_of_card _ (by rw [hfin, hq_card])
              have : q ∈ ({0, e} : Finset _) := hu ▸ Finset.mem_univ q
              simpa using this
            rcases hmem a with rfl | ha <;> rcases hmem b with rfl | hb
            · simp
            · simp [hb, he0]
            · simp [ha, he0]
            · have hee : e + e = 0 := by
                rcases hmem (e + e) with h0 | h1
                · exact h0
                · exfalso; apply he0
                  have hsub := congrArg (· - e) h1
                  rw [add_sub_cancel_right, sub_self] at hsub
                  exact hsub
              simp [ha, hb, he0, hee]; decide }
      refine ⟨g.comp (QuotientAddGroup.mk' S), ?_, fun x hx ↦ ?_⟩
      · intro h0
        obtain ⟨x, hx_eq⟩ := QuotientAddGroup.mk'_surjective S e
        have := congrArg (fun φ ↦ φ x) h0
        simp only [AddMonoidHom.comp_apply, hx_eq,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk, he0, ↓reduceIte, AddMonoidHom.zero_apply, g] at this
        exact one_ne_zero this
      · change g (QuotientAddGroup.mk x) = 0
        rw [(QuotientAddGroup.eq_zero_iff x).mpr hx]
        exact g.map_zero
    obtain ⟨f, hf0, hfS⟩ := hq_hom
    let c : Fin 4 → ZMod 2 := fun i ↦ f (Pi.single i 1)
    have hvec : ∀ x : Fin 4 → ZMod 2,
        x = ∑ i : Fin 4, (x i).val • Pi.single i (1 : ZMod 2) := by
      intro x; ext k
      rw [Finset.sum_apply, Fin.sum_univ_four]
      fin_cases k <;> simp [nsmul_eq_mul]
    have hc0 : c ≠ 0 := by
      intro hc
      apply hf0
      refine DFunLike.ext f 0 fun x ↦ ?_
      rw [hvec x, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_nsmul, show f (Pi.single i 1) = 0 from congrFun hc i, smul_zero]
    have hfx : ∀ x : Fin 4 → ZMod 2, f x = ∑ i : Fin 4, c i * x i := by
      intro x
      conv_lhs => rw [hvec x, map_sum]
      simp only [Fin.sum_univ_four, map_nsmul]
      simp only [nsmul_eq_mul, ZMod.natCast_zmod_val, c]
      ring
    have hker : ∀ x : Fin 4 → ZMod 2, (∑ i : Fin 4, c i * x i = 0) → x ∈ S := by
      let K : Finset (Fin 4 → ZMod 2) := Finset.univ.filter (fun x ↦ ∑ i : Fin 4, c i * x i = 0)
      have hK_card : K.card = 8 := o1Mod2_dec_eight_ker c hc0
      have hSK : (Finset.univ.filter (fun x ↦ x ∈ S)) ⊆ K := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, K] at hx ⊢
        rw [← hfx x]; exact hfS x hx
      have hS_card : (Finset.univ.filter (fun x ↦ x ∈ S)).card = 8 := by
        rw [← Fintype.card_subtype (fun x ↦ x ∈ S), hcard]
      have heq := Finset.eq_of_subset_of_card_le hSK (by omega)
      intro x hx
      have : x ∈ Finset.univ.filter (fun x ↦ x ∈ S) := by
        rw [heq]; simp [K, hx]
      simpa using this
    apply o1Mod2_dec_eight_not_closed c hc0
    intro x hx g
    have hxS := hker x hx
    have hgxS := hS g x hxS
    rw [← mulO1Mod_two_eq, ← hfx _]
    exact hfS _ hgxS

private lemma o1Mod2_card_four (S : AddSubgroup (Fin 4 → ZMod 2))
    (hS : ∀ g : Fin 4, ∀ x ∈ S, mulO1Mod 2 (Pi.single g 1) x ∈ S)
    (hcard : Nat.card S = 4) :
    (∀ x, x ∈ S ↔ x ∈ L0_mod2) ∨ (∀ x, x ∈ S ↔ x ∈ L1_mod2) ∨
      (∀ x, x ∈ S ↔ x ∈ L2_mod2) := by
  classical
  let : Fintype S := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card] at hcard
  have hv_ex : ∃ v ∈ S, v ≠ 0 := by
    by_contra h; push Not at h
    have : Fintype.card S ≤ 1 := Fintype.card_le_one_iff.mpr fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      simp only [Subtype.ext_iff]; rw [h a ha, h b hb]
    omega
  obtain ⟨v, hvS, hv0⟩ := hv_ex
  have hw_ex : ∃ w ∈ S, w ≠ 0 ∧ w ≠ v := by
    by_contra h; push Not at h
    have hsub : Finset.univ ⊆ ({⟨0, S.zero_mem⟩, ⟨v, hvS⟩} : Finset S) := by
      rintro ⟨x, hx⟩ _
      by_cases hx0 : x = 0
      · simp [hx0]
      · simp [h x hx hx0]
    have : Fintype.card S ≤ 2 := le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
    omega
  obtain ⟨w, hwS, hw0, hwv⟩ := hw_ex
  let T : Finset (Fin 4 → ZMod 2) := {0, v, w, v + w}
  have hT_sub : ∀ x ∈ T, x ∈ S := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact S.zero_mem
    · exact hvS
    · exact hwS
    · exact S.add_mem hvS hwS
  have hT_card : T.card = 4 := by
    have hvw0 : v + w ≠ 0 := by
      intro h; apply hwv
      have hvv : v + v = 0 := by ext i; exact CharTwo.add_self_eq_zero (v i)
      calc w = (v + v) + w := by rw [hvv, zero_add]
        _ = v + (v + w) := add_assoc _ _ _
        _ = v := by rw [h, add_zero]
    have hvwv : v + w ≠ v := fun h ↦ hw0 (by simpa using congrArg (· - v) h)
    have hvww : v + w ≠ w := fun h ↦ hv0 (by simpa using congrArg (· - w) h)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hvww.symm]
    · simp [hwv.symm, hvwv.symm]
    · simp [hv0.symm, hw0.symm, hvw0.symm]
  have hS_eq_T : ∀ x, x ∈ S ↔ x ∈ T := by
    have hS_fin : (Finset.univ.filter (fun x ↦ x ∈ S)).card = 4 := by
      rw [← Fintype.card_subtype (fun x ↦ x ∈ S), hcard]
    have hTS : T ⊆ Finset.univ.filter (fun x ↦ x ∈ S) := fun x hx ↦ by
      simp [hT_sub x hx]
    have heq := Finset.eq_of_subset_of_card_le hTS (by omega)
    intro x
    calc x ∈ S ↔ x ∈ Finset.univ.filter (fun x ↦ x ∈ S) := by simp
      _ ↔ x ∈ T := by rw [heq]
  have hclosed : ∀ g : Fin 4,
      (mulO1ZMod2 (Pi.single g 1) v = 0 ∨ mulO1ZMod2 (Pi.single g 1) v = v ∨
        mulO1ZMod2 (Pi.single g 1) v = w ∨ mulO1ZMod2 (Pi.single g 1) v = v + w) ∧
      (mulO1ZMod2 (Pi.single g 1) w = 0 ∨ mulO1ZMod2 (Pi.single g 1) w = v ∨
        mulO1ZMod2 (Pi.single g 1) w = w ∨ mulO1ZMod2 (Pi.single g 1) w = v + w) := by
    intro g
    have hv' := (hS_eq_T _).mp (mulO1Mod_two_eq _ _ ▸ hS g v hvS)
    have hw' := (hS_eq_T _).mp (mulO1Mod_two_eq _ _ ▸ hS g w hwS)
    simpa [T, or_assoc] using And.intro hv' hw'
  rcases o1Mod2_dec_four_cases v w hv0 hw0 hwv hclosed with ⟨hvL, hwL⟩ | ⟨hvL, hwL⟩ | ⟨hvL, hwL⟩
  · left
    have hTL : T ⊆ L0_mod2 := by
      have hsub : ∀ x y : Fin 4 → ZMod 2, inL0b x = true → inL0b y = true →
          x ∈ L0_mod2 ∧ y ∈ L0_mod2 ∧ x + y ∈ L0_mod2 := by
        decide
      have h0 : (0 : Fin 4 → ZMod 2) ∈ L0_mod2 := by decide
      obtain ⟨hvM, hwM, hvwM⟩ := hsub v w hvL hwL
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hL_card : L0_mod2.card = 4 := by decide
    have heq := Finset.eq_of_subset_of_card_le hTL (by omega)
    intro x; rw [hS_eq_T, heq]
  · right; left
    have hTL : T ⊆ L1_mod2 := by
      have hsub : ∀ x y : Fin 4 → ZMod 2, inL1b x = true → inL1b y = true →
          x ∈ L1_mod2 ∧ y ∈ L1_mod2 ∧ x + y ∈ L1_mod2 := by
        decide
      have h0 : (0 : Fin 4 → ZMod 2) ∈ L1_mod2 := by decide
      obtain ⟨hvM, hwM, hvwM⟩ := hsub v w hvL hwL
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hL_card : L1_mod2.card = 4 := by decide
    have heq := Finset.eq_of_subset_of_card_le hTL (by omega)
    intro x; rw [hS_eq_T, heq]
  · right; right
    have hTL : T ⊆ L2_mod2 := by
      have hsub : ∀ x y : Fin 4 → ZMod 2, inL2b x = true → inL2b y = true →
          x ∈ L2_mod2 ∧ y ∈ L2_mod2 ∧ x + y ∈ L2_mod2 := by
        decide
      have h0 : (0 : Fin 4 → ZMod 2) ∈ L2_mod2 := by decide
      obtain ⟨hvM, hwM, hvwM⟩ := hsub v w hvL hwL
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hL_card : L2_mod2.card = 4 := by decide
    have heq := Finset.eq_of_subset_of_card_le hTL (by omega)
    intro x; rw [hS_eq_T, heq]

/-! ### Minkowski's theorem and `h(B₁₁) = 2` -/

private lemma nrd_pos_B11 {x : B11} (hx : x ≠ 0) : 0 < nrd x := by
  simp only [nrd]
  have h0 : 0 ≤ x.re ^ 2 := sq_nonneg _
  have h1 : 0 ≤ x.imI ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 11 * x.imJ ^ 2 := by positivity
  have h3 : 0 ≤ 11 * x.imK ^ 2 := by positivity
  by_contra h
  have hz : x.re ^ 2 + x.imI ^ 2 + 11 * x.imJ ^ 2 + 11 * x.imK ^ 2 = 0 := by linarith
  have hr : x.re = 0 := sq_eq_zero_iff.mp (by linarith)
  have hi : x.imI = 0 := sq_eq_zero_iff.mp (by linarith)
  have hj : x.imJ = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hk : x.imK = 0 := sq_eq_zero_iff.mp (by nlinarith)
  exact hx (by ext <;> assumption)

private lemma nrd_mul_B11 (a b : B11) : nrd (a * b) = nrd a * nrd b := by
  simp only [nrd, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
  ring

private lemma det_mulO1_left (v : Fin 4 → ℤ) :
    (Matrix.of (fun i j : Fin 4 ↦
      ((TauTrack.GrossZagier.mulO1 (Pi.single i 1) v j : ℤ) : ℝ))).det =
      (nrd (ofCoord basisO1 v) : ℝ) ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.submatrix,
    Fin.succAbove, Matrix.det_succ_row_zero, TauTrack.GrossZagier.mulO1, nrd,
    TauTrack.GrossZagier.ofCoord_O1, Pi.single_apply]
  ring

section
open scoped Pointwise

private lemma fundamentalDomain_sublattice_measure {E : Type*} [NormedAddCommGroup E]
    [MeasureTheory.MeasureSpace E] [BorelSpace E]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure E)]
    {L L₀ : AddSubgroup E}
    {F F₀ : Set E} (hF : MeasureTheory.IsAddFundamentalDomain L F)
    (hF₀ : MeasureTheory.IsAddFundamentalDomain L₀ F₀)
    (hL : L ≤ L₀) [Countable L] [Countable L₀]
    [Finite (L₀ ⧸ L.addSubgroupOf L₀)] :
    MeasureTheory.volume F =
      (Nat.card (L₀ ⧸ L.addSubgroupOf L₀) : ENNReal) * MeasureTheory.volume F₀ := by
  let Q := L₀ ⧸ L.addSubgroupOf L₀
  let s : Q → L₀ := Quotient.out
  have : Countable Q := Finite.to_countable
  have hbij : Function.Bijective (fun p : L × Q ↦ (⟨p.1.1, hL p.1.2⟩ + s p.2 : L₀)) := by
    constructor
    · rintro ⟨⟨a₁, ha₁⟩, q₁⟩ ⟨⟨a₂, ha₂⟩, q₂⟩ heq
      have hq : q₁ = q₂ := by
        have := congrArg (QuotientAddGroup.mk' (L.addSubgroupOf L₀)) heq
        simp only [map_add, QuotientAddGroup.mk'_apply] at this
        have h1 : (⟨a₁, hL ha₁⟩ : L₀) ∈ L.addSubgroupOf L₀ := ha₁
        have h2 : (⟨a₂, hL ha₂⟩ : L₀) ∈ L.addSubgroupOf L₀ := ha₂
        rw [(QuotientAddGroup.eq_zero_iff _).mpr h1, (QuotientAddGroup.eq_zero_iff _).mpr h2,
          zero_add, zero_add] at this
        simpa [s] using this
      subst hq
      have ha : a₁ = a₂ := by
        have := congrArg Subtype.val (add_right_cancel heq)
        exact this
      simp [ha]
    · intro g
      let q : Q := QuotientAddGroup.mk' (L.addSubgroupOf L₀) g
      have hdiff : g - s q ∈ L.addSubgroupOf L₀ := by
        rw [← QuotientAddGroup.eq_zero_iff]
        change QuotientAddGroup.mk' (L.addSubgroupOf L₀) (g - s q) = 0
        rw [map_sub, QuotientAddGroup.mk'_apply]
        simp [q, s]
      refine ⟨⟨⟨(g - s q).1, hdiff⟩, q⟩, ?_⟩
      ext; simp
  have h1 : MeasureTheory.volume F =
      ∑' g : L₀, MeasureTheory.volume (F ∩ (g +ᵥ F₀)) :=
    hF₀.measure_eq_tsum' F
  rw [h1, ← Equiv.tsum_eq (Equiv.ofBijective _ hbij)]
  rw [tsum_prod']
  rw [tsum_comm]
  have hterm : ∀ q : Q,
      (∑' l : L, MeasureTheory.volume (F ∩ ((⟨l.1, hL l.2⟩ + s q : L₀) +ᵥ F₀))) =
        MeasureTheory.volume F₀ := by
    intro q
    have hq_eq : ∀ l : L,
        MeasureTheory.volume (F ∩ ((⟨l.1, hL l.2⟩ + s q : L₀) +ᵥ F₀)) =
          MeasureTheory.volume (((-l) +ᵥ F) ∩ (s q +ᵥ F₀)) := by
      intro l
      have hv : MeasureTheory.volume (((-l) +ᵥ F) ∩ (s q +ᵥ F₀)) =
          MeasureTheory.volume ((l : E) +ᵥ (((-l) +ᵥ F) ∩ (s q +ᵥ F₀))) :=
        (MeasureTheory.measure_vadd MeasureTheory.volume (l : E) _).symm
      have hA : (l : E) +ᵥ ((-l) +ᵥ F) = F := by
        change (l : E) +ᵥ (-(l : E) +ᵥ F) = F
        rw [vadd_vadd, add_neg_cancel, zero_vadd]
      have hB : (l : E) +ᵥ (s q +ᵥ F₀) = (⟨l.1, hL l.2⟩ + s q : L₀) +ᵥ F₀ := by
        change (l : E) +ᵥ ((s q : E) +ᵥ F₀) = ((l : E) + (s q : E)) +ᵥ F₀
        rw [vadd_vadd]
      rw [hv, Set.vadd_set_inter, hA, hB]
    simp_rw [hq_eq]
    rw [← Equiv.tsum_eq (Equiv.neg L)]
    simp_rw [Equiv.neg_apply, neg_neg]
    have hsum : (∑' g : L, MeasureTheory.volume ((g +ᵥ F) ∩ (s q +ᵥ F₀))) =
        ∑' g : L, MeasureTheory.volume ((s q +ᵥ F₀) ∩ (g +ᵥ F)) := by
      congr 1; ext g; rw [Set.inter_comm]
    rw [hsum, ← hF.measure_eq_tsum' (s q +ᵥ F₀)]
    exact MeasureTheory.measure_vadd MeasureTheory.volume (s q : E) F₀
  have : Fintype Q := Fintype.ofFinite Q
  calc (∑' q : Q, ∑' l : L, MeasureTheory.volume (F ∩ ((⟨l.1, hL l.2⟩ + s q : L₀) +ᵥ F₀)))
      = ∑' _ : Q, MeasureTheory.volume F₀ := tsum_congr hterm
    _ = (Nat.card Q : ENNReal) * MeasureTheory.volume F₀ := by
        rw [tsum_fintype]
        simp [Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card]

end

private lemma ofCoord_O1_injective : Function.Injective (ofCoord basisO1) := by
  intro x y h
  have h1 := congrArg QuaternionAlgebra.re h
  have h2 := congrArg QuaternionAlgebra.imI h
  have h3 := congrArg QuaternionAlgebra.imJ h
  have h4 := congrArg QuaternionAlgebra.imK h
  simp only [TauTrack.GrossZagier.ofCoord_O1] at h1 h2 h3 h4
  have hx2 : x 2 = y 2 := by exact_mod_cast (by linarith : (x 2 : ℚ) = y 2)
  have hx3 : x 3 = y 3 := by exact_mod_cast (by linarith : (x 3 : ℚ) = y 3)
  have hx0 : x 0 = y 0 := by
    have : (x 0 : ℚ) = y 0 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr hx2]
    exact_mod_cast this
  have hx1 : x 1 = y 1 := by
    have : (x 1 : ℚ) = y 1 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr hx3]
    exact_mod_cast this
  ext i; fin_cases i <;> assumption

private noncomputable def coordO1Hom : (Fin 4 → ℤ) →+ O1.toAddSubgroup where
  toFun v := ⟨ofCoord basisO1 v, ⟨v, rfl⟩⟩
  map_zero' := Subtype.ext (by ext <;> simp [TauTrack.GrossZagier.ofCoord_O1])
  map_add' a b := Subtype.ext (by ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring)

private noncomputable def coordO1Equiv : (Fin 4 → ℤ) ≃+ O1.toAddSubgroup :=
  AddEquiv.ofBijective coordO1Hom
    ⟨fun _ _ h ↦ ofCoord_O1_injective (congrArg Subtype.val h),
     fun ⟨_, ⟨v, rfl⟩⟩ ↦ ⟨v, rfl⟩⟩

private def leftMulO1Hom (v : Fin 4 → ℤ) : (Fin 4 → ℤ) →+ (Fin 4 → ℤ) where
  toFun u := TauTrack.GrossZagier.mulO1 u v
  map_zero' := by ext i; fin_cases i <;> simp [TauTrack.GrossZagier.mulO1]
  map_add' u₁ u₂ := by ext i; fin_cases i <;> simp [TauTrack.GrossZagier.mulO1] <;> ring

private lemma leftMulO1Hom_eq (u v : Fin 4 → ℤ) :
    ofCoord basisO1 (leftMulO1Hom v u) = ofCoord basisO1 u * ofCoord basisO1 v :=
  (TauTrack.GrossZagier.ofCoord_mul_O1 u v).symm

private lemma leftMulO1Hom_injective {v : Fin 4 → ℤ} (hv : v ≠ 0) :
    Function.Injective (leftMulO1Hom v) := by
  intro u₁ u₂ h
  have hx : ofCoord basisO1 v ≠ 0 := fun h0 ↦
    hv (ofCoord_O1_injective (by simpa [TauTrack.GrossZagier.ofCoord_O1] using h0))
  have h1 : ofCoord basisO1 u₁ * ofCoord basisO1 v = ofCoord basisO1 u₂ * ofCoord basisO1 v := by
    rw [← leftMulO1Hom_eq, ← leftMulO1Hom_eq, h]
  have h2 : (ofCoord basisO1 u₁ - ofCoord basisO1 u₂) * ofCoord basisO1 v = 0 := by
    rw [sub_mul, h1, sub_self]
  have h3 : nrd (ofCoord basisO1 u₁ - ofCoord basisO1 u₂) * nrd (ofCoord basisO1 v) = 0 := by
    rw [← nrd_mul_B11, h2]; simp [nrd]
  have hn : nrd (ofCoord basisO1 v) ≠ 0 := ne_of_gt (nrd_pos_B11 hx)
  have hnu : nrd (ofCoord basisO1 u₁ - ofCoord basisO1 u₂) = 0 := by
    rcases mul_eq_zero.mp h3 with h0 | h0
    · exact h0
    · exact absurd h0 hn
  have hdiff : ofCoord basisO1 u₁ - ofCoord basisO1 u₂ = 0 := by
    by_contra hne
    exact absurd hnu (ne_of_gt (nrd_pos_B11 hne))
  exact ofCoord_O1_injective (sub_eq_zero.mp hdiff)

private lemma minkowski_O1 (I : AddSubgroup B11) (hI_le : I ≤ O1.toAddSubgroup)
    (hI_mul : ∀ r ∈ O1, ∀ x ∈ I, r * x ∈ I) (hI_ne : I ≠ ⊥) :
    let I_coord : AddSubgroup (Fin 4 → ℤ) :=
      (I.addSubgroupOf O1.toAddSubgroup).map coordO1Equiv.symm.toAddMonoidHom
    ∃ v : Fin 4 → ℤ, v ≠ 0 ∧ ofCoord basisO1 v ∈ I ∧
      (leftMulO1Hom v).range.relIndex I_coord < 9 := by
  intro I_coord
  have hI_ne' : ∃ x ∈ I, x ≠ 0 := by
    by_contra h; push Not at h
    apply hI_ne; ext x
    simp only [AddSubgroup.mem_bot]
    exact ⟨fun hx ↦ h x hx, fun h0 ↦ h0 ▸ I.zero_mem⟩
  obtain ⟨x₀, hx₀I, hx₀0⟩ := hI_ne'
  obtain ⟨v₀, hv₀_eq⟩ := (show x₀ ∈ O1 from hI_le hx₀I)
  have hv₀0 : v₀ ≠ 0 := fun h0 ↦ hx₀0 (by
    rw [← hv₀_eq, h0]; ext <;> simp [TauTrack.GrossZagier.ofCoord_O1])
  have hv₀_mem : v₀ ∈ I_coord := by
    refine ⟨⟨x₀, hI_le hx₀I⟩, hx₀I, ?_⟩
    apply coordO1Equiv.injective
    simp [coordO1Equiv, coordO1Hom, hv₀_eq]
  let intToReal : (Fin 4 → ℤ) →+ (Fin 4 → ℝ) :=
    { toFun := fun v i ↦ (v i : ℝ)
      map_zero' := by ext i; simp
      map_add' := fun a b ↦ by ext i; simp }
  let embed : (Fin 4 → ℤ) →+ (Fin 4 → ℝ) := T11Lin.toAddMonoidHom.comp intToReal
  have hembed_inj : Function.Injective embed := by
    intro a b h
    have h1 : intToReal a = intToReal b := T11Lin.injective h
    ext i
    have hi : (a i : ℝ) = (b i : ℝ) := congrFun h1 i
    exact_mod_cast hi
  let L₀ : AddSubgroup (Fin 4 → ℝ) := AddSubgroup.map embed ⊤
  let b₀ : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) :=
    (Pi.basisFun ℝ (Fin 4)).map T11Lin
  have hb₀_apply : ∀ i, b₀ i = T11 (Pi.single i 1) := fun i ↦ by
    simp [b₀, T11Lin]
  have hL₀_span : L₀ = Submodule.toAddSubgroup (Submodule.span ℤ (Set.range b₀)) := by
    ext y
    simp only [L₀, AddSubgroup.mem_map, AddSubgroup.mem_top, true_and,
      Submodule.mem_toAddSubgroup, Submodule.mem_span_range_iff_exists_fun, hb₀_apply]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨v, ?_⟩
      have hv : intToReal v = ∑ i : Fin 4, v i • (Pi.single i 1 : Fin 4 → ℝ) := by
        ext k; simp [intToReal, Pi.single_apply, Finset.sum_apply]
      simp only [embed, AddMonoidHom.coe_comp, Function.comp_apply, hv, map_sum, map_zsmul]
      rfl
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      have hc : intToReal c = ∑ i : Fin 4, c i • (Pi.single i 1 : Fin 4 → ℝ) := by
        ext k; simp [intToReal, Pi.single_apply, Finset.sum_apply]
      simp only [embed, AddMonoidHom.coe_comp, Function.comp_apply, hc, map_sum, map_zsmul]
      rfl
  let F₀ := ZSpan.fundamentalDomain b₀
  have : Countable L₀ := by
    have : Countable (⊤ : AddSubgroup (Fin 4 → ℤ)) := inferInstance
    exact Function.Surjective.countable (f := fun u : (⊤ : AddSubgroup (Fin 4 → ℤ)) ↦
      (⟨embed u.1, ⟨u.1, u.2, rfl⟩⟩ : L₀)) (fun ⟨_, ⟨u, hu, rfl⟩⟩ ↦ ⟨⟨u, hu⟩, rfl⟩)
  have hF₀ : MeasureTheory.IsAddFundamentalDomain L₀ F₀ := by
    rw [hL₀_span]; exact ZSpan.isAddFundamentalDomain b₀ MeasureTheory.volume
  have hvol₀ : MeasureTheory.volume F₀ = ENNReal.ofReal (11 / 4) := by
    rw [ZSpan.volume_fundamentalDomain]
    have hmat : Matrix.of b₀ = Matrix.of (fun i : Fin 4 ↦ T11 (Pi.single i 1)) := by
      ext i j; simp [hb₀_apply]
    rw [hmat, det_T11_basis]
  have hsub_le : ∀ v ∈ I_coord, (leftMulO1Hom v).range ≤ I_coord := by
    intro v hv y hy
    obtain ⟨u, rfl⟩ := hy
    obtain ⟨⟨x, hxO1⟩, hxI, hxv⟩ := hv
    have hxv' : ofCoord basisO1 v = x := by
      have := congrArg (fun t ↦ (coordO1Equiv t : B11)) hxv
      simpa [coordO1Equiv, coordO1Hom] using this.symm
    refine ⟨⟨ofCoord basisO1 (leftMulO1Hom v u), ⟨leftMulO1Hom v u, rfl⟩⟩, ?_, ?_⟩
    · change ofCoord basisO1 (leftMulO1Hom v u) ∈ I
      rw [leftMulO1Hom_eq, hxv']
      exact hI_mul (ofCoord basisO1 u) ⟨u, rfl⟩ x hxI
    · exact coordO1Equiv.symm_apply_eq.mpr rfl
  have hfinite_of_le_nsmul : ∀ (L : AddSubgroup (Fin 4 → ℤ)) (d : ℕ), 0 < d →
      (∀ u : Fin 4 → ℤ, d • u ∈ L) → L.FiniteIndex := by
    intro L d hd hdu
    have : NeZero d := ⟨hd.ne'⟩
    let f : (Fin 4 → ZMod d) → ((Fin 4 → ℤ) ⧸ L) := fun r ↦
      QuotientAddGroup.mk' L (fun i ↦ (r i).val)
    have hsurj : Function.Surjective f := by
      intro q
      obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective L q
      refine ⟨fun i ↦ (u i : ZMod d), ?_⟩
      dsimp only [f]
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
      have hdiff : (-(fun i ↦ ((u i : ZMod d).val : ℤ)) + u) =
          d • (fun i ↦ (u i - ((u i : ZMod d).val : ℤ)) / (d : ℤ)) := by
        ext i
        have hdvd : (d : ℤ) ∣ u i - ((u i : ZMod d).val : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [ZMod.natCast_zmod_val, sub_self]
        simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, nsmul_eq_mul]
        rw [Int.mul_ediv_cancel' hdvd]
        ring
      rw [hdiff]
      exact hdu _
    have : Finite ((Fin 4 → ℤ) ⧸ L) := Finite.of_surjective f hsurj
    exact ⟨Nat.card_pos.ne'⟩
  have hstar_O1 : ∀ u : Fin 4 → ℤ, ∃ u' : Fin 4 → ℤ,
      ofCoord basisO1 u' = star (ofCoord basisO1 u) := by
    intro u
    refine ⟨![u 0 + u 2, -u 1, -u 2, -u 3], ?_⟩
    ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring
  have hrange_fin : ∀ v : Fin 4 → ℤ, v ≠ 0 → (leftMulO1Hom v).range.FiniteIndex := by
    intro v hv
    have hx0 : ofCoord basisO1 v ≠ 0 := fun h0 ↦
      hv (ofCoord_O1_injective (by simpa [TauTrack.GrossZagier.ofCoord_O1] using h0))
    have hn_pos : 0 < nrd (ofCoord basisO1 v) := nrd_pos_B11 hx0
    have hn_int : ∃ d : ℕ, 0 < d ∧ (nrd (ofCoord basisO1 v) : ℚ) = d := by
      have heven : ∃ m : ℤ, 2 * nrd (ofCoord basisO1 v) = 2 * m := by
        refine ⟨v 0 ^ 2 + v 1 ^ 2 + 3 * v 2 ^ 2 + 3 * v 3 ^ 2 + v 0 * v 2 + v 1 * v 3, ?_⟩
        simp [nrd, TauTrack.GrossZagier.ofCoord_O1]; ring
      obtain ⟨m, hm⟩ := heven
      have hnm : nrd (ofCoord basisO1 v) = m := by linarith
      have hm_pos : 0 < m := by exact_mod_cast hnm ▸ hn_pos
      refine ⟨m.toNat, Int.lt_toNat.mpr hm_pos, ?_⟩
      rw [hnm]; exact_mod_cast (Int.toNat_of_nonneg hm_pos.le).symm
    obtain ⟨d, hd, hnd⟩ := hn_int
    refine hfinite_of_le_nsmul _ d hd fun u ↦ ?_
    obtain ⟨vs, hvs⟩ := hstar_O1 v
    refine ⟨TauTrack.GrossZagier.mulO1 u vs, ?_⟩
    apply ofCoord_O1_injective
    have hsq : star (ofCoord basisO1 v) * ofCoord basisO1 v =
        ⟨nrd (ofCoord basisO1 v), 0, 0, 0⟩ := by
      ext <;> simp [nrd] <;> ring
    rw [leftMulO1Hom_eq, ← TauTrack.GrossZagier.ofCoord_mul_O1, hvs, mul_assoc, hsq]
    have hnd' : (nrd (ofCoord basisO1 v) : ℚ) = (d : ℚ) := hnd
    rw [hnd']
    ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring
  have hcard_map_embed : ∀ K : AddSubgroup (Fin 4 → ℤ),
      let K_real : AddSubgroup (Fin 4 → ℝ) := K.map embed
      Nat.card (L₀ ⧸ K_real.addSubgroupOf L₀) = Nat.card ((Fin 4 → ℤ) ⧸ K) := by
    intro K K_real
    let φ : (Fin 4 → ℤ) →+ (L₀ ⧸ K_real.addSubgroupOf L₀) :=
      (QuotientAddGroup.mk' (K_real.addSubgroupOf L₀)).comp
        ({ toFun := fun u ↦ ⟨embed u, ⟨u, AddSubgroup.mem_top _, rfl⟩⟩
           map_zero' := Subtype.ext embed.map_zero
           map_add' := fun a b ↦ Subtype.ext (embed.map_add a b) } : (Fin 4 → ℤ) →+ L₀)
    have hφ_surj : Function.Surjective φ := by
      intro q
      obtain ⟨⟨y, ⟨u, _, rfl⟩⟩, rfl⟩ := QuotientAddGroup.mk'_surjective (K_real.addSubgroupOf L₀) q
      exact ⟨u, rfl⟩
    have hφ_ker : φ.ker = K := by
      ext u
      simp only [AddMonoidHom.mem_ker, φ, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_addSubgroupOf, K_real, AddSubgroup.mem_map]
      exact ⟨fun ⟨w, hw, hwe⟩ ↦ hembed_inj hwe ▸ hw, fun hu ↦ ⟨u, hu, rfl⟩⟩
    rw [← hφ_ker]
    exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv).symm
  have hrange_index : ∀ v : Fin 4 → ℤ, v ≠ 0 →
      (leftMulO1Hom v).range.FiniteIndex ∧
      ((leftMulO1Hom v).range.index : ℝ) = (nrd (ofCoord basisO1 v) : ℝ) ^ 2 := by
    intro v hv
    have hfin := hrange_fin v hv
    refine ⟨hfin, ?_⟩
    let Mv : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of (fun i j : Fin 4 ↦ ((TauTrack.GrossZagier.mulO1 (Pi.single i 1) v j : ℤ) : ℝ))
    have hdet_Mv : Mv.det = (nrd (ofCoord basisO1 v) : ℝ) ^ 2 := det_mulO1_left v
    have hdet_ne : Mv.det ≠ 0 := by
      rw [hdet_Mv]
      have hx : ofCoord basisO1 v ≠ 0 := fun h0 ↦
        hv (ofCoord_O1_injective (by simpa [TauTrack.GrossZagier.ofCoord_O1] using h0))
      exact pow_ne_zero 2 (by exact_mod_cast ne_of_gt (nrd_pos_B11 hx))
    let Mv_equiv : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
      (Matrix.toLin' (Matrix.transpose Mv)).equivOfDetNeZero
        (by rw [LinearMap.det_toLin', Matrix.det_transpose]; exact hdet_ne)
    let bv : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) := (Pi.basisFun ℝ (Fin 4)).map (Mv_equiv.trans T11Lin)
    have hbv_apply : ∀ i : Fin 4, bv i = embed (leftMulO1Hom v (Pi.single i 1)) := fun i ↦ by
      simp only [bv, Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.trans_apply, Mv_equiv,
        embed, AddMonoidHom.coe_comp, Function.comp_apply, leftMulO1Hom]
      change T11Lin (Matrix.mulVec (Matrix.transpose Mv) (Pi.single i 1)) =
        T11Lin (intToReal (TauTrack.GrossZagier.mulO1 (Pi.single i 1) v))
      congr 1; ext j
      simp [Mv, Matrix.mulVec_single, intToReal]
    let Lv_real : AddSubgroup (Fin 4 → ℝ) := (leftMulO1Hom v).range.map embed
    have : Countable Lv_real :=
      Function.Surjective.countable (f := fun u : (leftMulO1Hom v).range ↦
        (⟨embed u.1, ⟨u.1, u.2, rfl⟩⟩ : Lv_real)) (fun ⟨_, ⟨u, hu, rfl⟩⟩ ↦ ⟨⟨u, hu⟩, rfl⟩)
    have hLv_span : Lv_real = Submodule.toAddSubgroup (Submodule.span ℤ (Set.range bv)) := by
      ext y
      simp only [Lv_real, AddSubgroup.mem_map, AddMonoidHom.mem_range,
        Submodule.mem_toAddSubgroup, Submodule.mem_span_range_iff_exists_fun, hbv_apply]
      constructor
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
        refine ⟨u, ?_⟩
        have hu : u = ∑ i : Fin 4, u i • (Pi.single i 1 : Fin 4 → ℤ) := by
          ext k; simp [Pi.single_apply, Finset.sum_apply]
        have hsum_eq : ∑ x : Fin 4, u x • embed ((leftMulO1Hom v) (Pi.single x 1)) =
            embed (∑ x : Fin 4, u x • (leftMulO1Hom v) (Pi.single x 1)) := by
          rw [map_sum]; simp only [map_zsmul]
        rw [hsum_eq]
        congr 1
        conv_rhs => rw [hu, map_sum]
        simp only [map_zsmul]
      · rintro ⟨c, rfl⟩
        refine ⟨leftMulO1Hom v c, ⟨c, rfl⟩, ?_⟩
        have hc : c = ∑ i : Fin 4, c i • (Pi.single i 1 : Fin 4 → ℤ) := by
          ext k; simp [Pi.single_apply, Finset.sum_apply]
        conv_lhs => rw [hc, map_sum, map_sum]
        simp only [map_zsmul]
    let Fv := ZSpan.fundamentalDomain bv
    have hFv : MeasureTheory.IsAddFundamentalDomain Lv_real Fv := by
      rw [hLv_span]; exact ZSpan.isAddFundamentalDomain bv MeasureTheory.volume
    have hvol_v : MeasureTheory.volume Fv = ENNReal.ofReal ((nrd (ofCoord basisO1 v) : ℝ) ^ 2 * (11 / 4)) := by
      rw [ZSpan.volume_fundamentalDomain]
      have hmat_bv : Matrix.of bv = Mv * Matrix.of (fun i : Fin 4 ↦ T11 (Pi.single i 1)) := by
        ext i j
        simp only [Matrix.of_apply, bv, Module.Basis.map_apply, Pi.basisFun_apply,
          LinearEquiv.trans_apply, Mv_equiv, T11Lin, LinearEquiv.coe_mk, Matrix.mul_apply]
        change T11 (Matrix.mulVec (Matrix.transpose Mv) (Pi.single i 1)) j = _
        have hcol : Matrix.mulVec (Matrix.transpose Mv) (Pi.single i 1) = fun k ↦ Mv i k := by
          ext k; simp [Matrix.mulVec_single]
        rw [hcol]
        fin_cases j <;> simp [T11, Fin.sum_univ_four] <;> ring
      rw [hmat_bv, Matrix.det_mul, abs_mul, hdet_Mv, det_T11_basis,
        abs_of_nonneg (sq_nonneg _)]
    have hLv_le : Lv_real ≤ L₀ := by
      rintro _ ⟨u, _, rfl⟩; exact ⟨u, AddSubgroup.mem_top _, rfl⟩
    have hcard_eq : Nat.card (L₀ ⧸ Lv_real.addSubgroupOf L₀) = (leftMulO1Hom v).range.index :=
      hcard_map_embed (leftMulO1Hom v).range
    have : Finite (L₀ ⧸ Lv_real.addSubgroupOf L₀) :=
      Nat.finite_of_card_ne_zero (by rw [hcard_eq]; exact Nat.card_pos.ne')
    have hsub := fundamentalDomain_sublattice_measure hFv hF₀ hLv_le
    rw [hvol_v, hvol₀, hcard_eq, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hsub
    have hreal := ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity) |>.mp hsub
    linarith
  have : (leftMulO1Hom v₀).range.FiniteIndex := (hrange_index v₀ hv₀0).1
  have hLv₀_le : (leftMulO1Hom v₀).range ≤ I_coord := hsub_le v₀ hv₀_mem
  have : I_coord.FiniteIndex := AddSubgroup.finiteIndex_of_le hLv₀_le
  let k : ℕ := I_coord.index
  have hk_pos : 0 < k := Nat.card_pos
  have hfinrank : Module.finrank ℤ I_coord.toIntSubmodule = 4 := by
    have hle : Module.finrank ℤ I_coord.toIntSubmodule ≤ 4 := by
      simpa using Submodule.finrank_le I_coord.toIntSubmodule
    have hge : 4 ≤ Module.finrank ℤ I_coord.toIntSubmodule := by
      let f : (Fin 4 → ℤ) →ₗ[ℤ] I_coord.toIntSubmodule :=
        { toFun := fun u ↦ ⟨leftMulO1Hom v₀ u, hLv₀_le ⟨u, rfl⟩⟩
          map_add' := fun a b ↦ Subtype.ext ((leftMulO1Hom v₀).map_add a b)
          map_smul' := fun c a ↦ Subtype.ext (by
            change leftMulO1Hom v₀ (c • a) = c • leftMulO1Hom v₀ a
            ext i; fin_cases i <;> simp [leftMulO1Hom, TauTrack.GrossZagier.mulO1] <;> ring) }
      have hfinj : Function.Injective f := fun a b h ↦
        leftMulO1Hom_injective hv₀0 (congrArg Subtype.val h)
      simpa using LinearMap.finrank_le_finrank_of_injective hfinj
    omega
  let bI : Module.Basis (Fin 4) ℤ I_coord.toIntSubmodule :=
    (Module.Free.chooseBasis ℤ I_coord.toIntSubmodule).reindex
      (Fintype.equivFinOfCardEq (by
        rw [← Module.finrank_eq_card_chooseBasisIndex, hfinrank]))
  let bI_real : Fin 4 → (Fin 4 → ℝ) := fun i ↦ embed (bI i : Fin 4 → ℤ)
  have hbI_top : ⊤ ≤ Submodule.span ℝ (Set.range bI_real) := by
    intro y _
    have hy_span : y ∈ Submodule.span ℝ (Set.range b₀) := by simp [b₀.span_eq]
    refine Submodule.span_le.mpr ?_ hy_span
    rintro _ ⟨i, rfl⟩
    have hki : k • (Pi.single i 1 : Fin 4 → ℤ) ∈ I_coord :=
      I_coord.nsmul_index_mem (Pi.single i 1)
    have hki_sub : (⟨k • (Pi.single i 1 : Fin 4 → ℤ), hki⟩ : I_coord.toIntSubmodule) ∈
        Submodule.span ℤ (Set.range bI) := bI.mem_span _
    rw [Submodule.mem_span_range_iff_exists_fun] at hki_sub
    obtain ⟨c, hc⟩ := hki_sub
    have hc_val : k • (Pi.single i 1 : Fin 4 → ℤ) = ∑ j : Fin 4, c j • (bI j : Fin 4 → ℤ) := by
      have := congrArg Subtype.val hc
      simpa using this.symm
    have hlin (a : ℤ) (w : Fin 4 → ℤ) : embed (a • w) = (a : ℝ) • embed w := by
      have h1 : intToReal (a • w) = (a : ℝ) • intToReal w := by
        ext t; simp [intToReal]
      change T11Lin (intToReal (a • w)) = (a : ℝ) • T11Lin (intToReal w)
      rw [h1, map_smul]
    have hem_val : (k : ℝ) • b₀ i = ∑ j : Fin 4, (c j : ℝ) • bI_real j := by
      have h1 := congrArg embed hc_val
      have h2 : embed (k • (Pi.single i 1 : Fin 4 → ℤ)) = (k : ℝ) • b₀ i := by
        have h3 : intToReal (k • (Pi.single i 1 : Fin 4 → ℤ)) = (k : ℝ) • (Pi.single i 1 : Fin 4 → ℝ) := by
          ext t; by_cases ht : t = i <;> simp [intToReal, ht]
        change T11Lin (intToReal (k • (Pi.single i 1 : Fin 4 → ℤ))) = (k : ℝ) • b₀ i
        rw [h3, map_smul, hb₀_apply]; rfl
      rw [h2, map_sum] at h1
      simp_rw [hlin] at h1
      exact h1
    have hmem_sum : ∑ j : Fin 4, (c j : ℝ) • bI_real j ∈ Submodule.span ℝ (Set.range bI_real) :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [← hem_val] at hmem_sum
    exact (Submodule.smul_mem_iff _ (by positivity : (k : ℝ) ≠ 0)).mp hmem_sum
  let b_real : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) :=
    Module.Basis.mk (linearIndependent_of_top_le_span_of_card_eq_finrank hbI_top (by simp)) hbI_top
  let LI_real : AddSubgroup (Fin 4 → ℝ) := I_coord.map embed
  have : Countable LI_real :=
    Function.Surjective.countable (f := fun u : I_coord ↦
      (⟨embed u.1, ⟨u.1, u.2, rfl⟩⟩ : LI_real)) (fun ⟨_, ⟨u, hu, rfl⟩⟩ ↦ ⟨⟨u, hu⟩, rfl⟩)
  have hLI_span : LI_real = Submodule.toAddSubgroup (Submodule.span ℤ (Set.range b_real)) := by
    ext y
    simp only [LI_real, AddSubgroup.mem_map, Submodule.mem_toAddSubgroup,
      Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨u, huI, rfl⟩
      have hu_span : (⟨u, huI⟩ : I_coord.toIntSubmodule) ∈ Submodule.span ℤ (Set.range bI) :=
        bI.mem_span _
      rw [Submodule.mem_span_range_iff_exists_fun] at hu_span
      obtain ⟨c, hc⟩ := hu_span
      have hc_val : u = ∑ j : Fin 4, c j • (bI j : Fin 4 → ℤ) := by
        simpa using (congrArg Subtype.val hc).symm
      refine ⟨c, ?_⟩
      have hlin (a : ℤ) (w : Fin 4 → ℤ) : embed (a • w) = (a : ℝ) • embed w := by
        have h1 : intToReal (a • w) = (a : ℝ) • intToReal w := by
          ext i; simp [intToReal]
        change T11Lin (intToReal (a • w)) = (a : ℝ) • T11Lin (intToReal w)
        rw [h1, map_smul]
      rw [hc_val, map_sum]
      simp_rw [hlin]
      simp only [b_real, Module.Basis.coe_mk, bI_real]
      exact Finset.sum_congr rfl fun j _ ↦ (Int.cast_smul_eq_zsmul ℝ (c j) _).symm
    · rintro ⟨c, rfl⟩
      have hlin (a : ℤ) (w : Fin 4 → ℤ) : embed (a • w) = (a : ℝ) • embed w := by
        have h1 : intToReal (a • w) = (a : ℝ) • intToReal w := by
          ext i; simp [intToReal]
        change T11Lin (intToReal (a • w)) = (a : ℝ) • T11Lin (intToReal w)
        rw [h1, map_smul]
      refine ⟨∑ j : Fin 4, c j • (bI j : Fin 4 → ℤ),
        I_coord.sum_mem fun j _ ↦ I_coord.zsmul_mem (bI j).2 _, ?_⟩
      rw [map_sum]
      simp_rw [hlin]
      simp only [b_real, Module.Basis.coe_mk, bI_real]
      exact Finset.sum_congr rfl fun j _ ↦ Int.cast_smul_eq_zsmul ℝ (c j) _
  let FI := ZSpan.fundamentalDomain b_real
  have hFI : MeasureTheory.IsAddFundamentalDomain LI_real FI := by
    rw [hLI_span]; exact ZSpan.isAddFundamentalDomain b_real MeasureTheory.volume
  have hLI_le : LI_real ≤ L₀ := by
    rintro _ ⟨u, _, rfl⟩; exact ⟨u, AddSubgroup.mem_top _, rfl⟩
  have hvol_I : MeasureTheory.volume FI = ENNReal.ofReal ((k : ℝ) * (11 / 4)) := by
    have hcard_eq : Nat.card (L₀ ⧸ LI_real.addSubgroupOf L₀) = k :=
      hcard_map_embed I_coord
    have : Finite (L₀ ⧸ LI_real.addSubgroupOf L₀) :=
      Nat.finite_of_card_ne_zero (by rw [hcard_eq]; exact hk_pos.ne')
    have hsub := fundamentalDomain_sublattice_measure hFI hF₀ hLI_le
    rw [hsub, hcard_eq, hvol₀, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  -- Apply Minkowski's theorem to the Euclidean ball of radius R
  let R : ℝ := Real.sqrt (Real.sqrt (88.5 * (k : ℝ) / Real.pi ^ 2))
  have hR_pos : 0 < R := by positivity
  let s : Set (Fin 4 → ℝ) := (WithLp.equiv 2 (Fin 4 → ℝ)) '' Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) R
  have hs_symm : ∀ x ∈ s, -x ∈ s := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨-y, ?_, rfl⟩
    simpa [Metric.mem_ball, dist_zero_right, norm_neg] using hy
  have hs_conv : Convex ℝ s :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 4)) R).linear_image
      (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toLinearMap
  have hs_vol : MeasureTheory.volume s = ENNReal.ofReal (R ^ 4 * Real.pi ^ 2 / 2) := by
    have hmp := PiLp.volume_preserving_toLp (Fin 4)
    have hs_eq : s = (WithLp.toLp 2 (V := Fin 4 → ℝ)) ⁻¹'
        Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) R := by
      ext x
      simp only [s, Set.mem_image, Metric.mem_ball, dist_zero_right, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨WithLp.toLp 2 x, hx, rfl⟩⟩
    rw [hs_eq, hmp.measure_preimage (measurableSet_ball.nullMeasurableSet)]
    rw [EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin]
    have hG : Real.Gamma ((4 : ℕ) / 2 + 1) = 2 := by
      norm_num [Real.Gamma_nat_eq_factorial]
    rw [hG, ← ENNReal.ofReal_pow hR_pos.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpi : Real.sqrt Real.pi ^ 4 = Real.pi ^ 2 := by
      calc Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 := by ring
        _ = Real.pi ^ 2 := by rw [Real.sq_sqrt Real.pi_pos.le]
    rw [hpi]; ring
  have hR4 : R ^ 4 = 88.5 * (k : ℝ) / Real.pi ^ 2 := by
    have h1 : R ^ 2 = Real.sqrt (88.5 * (k : ℝ) / Real.pi ^ 2) :=
      Real.sq_sqrt (by positivity)
    calc R ^ 4 = (R ^ 2) ^ 2 := by ring
      _ = 88.5 * (k : ℝ) / Real.pi ^ 2 := by rw [h1, Real.sq_sqrt (by positivity)]
  have hmink_ineq : MeasureTheory.volume FI * 2 ^ Module.finrank ℝ (Fin 4 → ℝ) < MeasureTheory.volume s := by
    rw [hvol_I, hs_vol, hR4, Module.finrank_fin_fun]
    have h1 : (2 : ENNReal) ^ 4 = ENNReal.ofReal 16 := by norm_num
    rw [h1, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ?_
    have hpi0 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
    calc (k : ℝ) * (11 / 4) * 16 = 44 * k := by ring
      _ < 44.25 * k := by nlinarith [show (0 : ℝ) < k from Nat.cast_pos.mpr hk_pos]
      _ = 88.5 * k / Real.pi ^ 2 * Real.pi ^ 2 / 2 := by field_simp [hpi0]; ring
  obtain ⟨y, hy0, hys⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hFI hs_symm hs_conv hmink_ineq
  obtain ⟨v, hvI, hvy⟩ := y.2
  have hv0 : v ≠ 0 := by
    intro h0; apply hy0; ext1
    rw [← hvy, h0, map_zero]; rfl
  obtain ⟨z, hz_ball, hz_eq⟩ := hys
  have hz_norm : ∑ i : Fin 4, (z i) ^ 2 < R ^ 2 := by
    have hlt : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz_ball
    have hsq : ‖z‖ ^ 2 < R ^ 2 := sq_lt_sq' (by linarith [norm_nonneg z]) hlt
    simpa [EuclideanSpace.norm_sq_eq] using hsq
  have hvy_eq : embed v = WithLp.equiv 2 (Fin 4 → ℝ) z := hvy.trans hz_eq.symm
  have hnrd_lt : (nrd (ofCoord basisO1 v) : ℝ) ^ 2 < 9 * (k : ℝ) := by
    have hsum_eq : (nrd (ofCoord basisO1 v) : ℝ) = ∑ i : Fin 4, (z i) ^ 2 := by
      rw [← sum_sq_T11 v]
      congr 1; ext i
      have hi : T11 (fun j ↦ (v j : ℝ)) i = z.ofLp i := congrFun hvy_eq i
      rw [hi]
    have hnrd_lt_R2 : (nrd (ofCoord basisO1 v) : ℝ) < R ^ 2 := hsum_eq ▸ hz_norm
    have hnrd_nonneg : 0 ≤ (nrd (ofCoord basisO1 v) : ℝ) := by
      exact_mod_cast (nrd_pos_B11 fun h0 ↦ hv0 (ofCoord_O1_injective
        (by simpa [TauTrack.GrossZagier.ofCoord_O1] using h0))).le
    have hsq : (nrd (ofCoord basisO1 v) : ℝ) ^ 2 < R ^ 4 := by
      calc (nrd (ofCoord basisO1 v) : ℝ) ^ 2 < (R ^ 2) ^ 2 :=
            sq_lt_sq' (by linarith) hnrd_lt_R2
        _ = R ^ 4 := by ring
    rw [hR4] at hsq
    have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hpi_sq : (9.8596 : ℝ) < Real.pi ^ 2 := by nlinarith
    have h88 : 88.5 * (k : ℝ) / Real.pi ^ 2 < 9 * (k : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [show (0 : ℝ) < k from Nat.cast_pos.mpr hk_pos]
    exact lt_trans hsq h88
  have hrel : (leftMulO1Hom v).range.relIndex I_coord < 9 := by
    have hmul : (leftMulO1Hom v).range.relIndex I_coord * k = (leftMulO1Hom v).range.index :=
      AddSubgroup.relIndex_mul_index (hsub_le v hvI)
    have hmul_real : ((leftMulO1Hom v).range.relIndex I_coord : ℝ) * k =
        (nrd (ofCoord basisO1 v) : ℝ) ^ 2 := by
      rw [← (hrange_index v hv0).2, ← hmul, Nat.cast_mul]
    have hlt_real : ((leftMulO1Hom v).range.relIndex I_coord : ℝ) * k < 9 * k :=
      hmul_real.symm ▸ hnrd_lt
    have hlt_rel : ((leftMulO1Hom v).range.relIndex I_coord : ℝ) < 9 :=
      lt_of_mul_lt_mul_right hlt_real (Nat.cast_nonneg k)
    exact_mod_cast hlt_rel
  obtain ⟨⟨x, hxO1⟩, hxI, hxv⟩ := hvI
  have hxv' : ofCoord basisO1 v = x := by
    have := congrArg (fun t ↦ (coordO1Equiv t : B11)) hxv
    simpa [coordO1Equiv, coordO1Hom] using this.symm
  exact ⟨v, hv0, hxv' ▸ hxI, hrel⟩

private lemma mulO1_mod_two (a b : Fin 4 → ℤ) (i : Fin 4) :
    ((TauTrack.GrossZagier.mulO1 a b i : ℤ) : ZMod 2) =
      mulO1ZMod2 (fun j ↦ (a j : ZMod 2)) (fun j ↦ (b j : ZMod 2)) i := by
  have h3 : (3 : ZMod 2) = 1 := by decide
  fin_cases i <;>
    simp [TauTrack.GrossZagier.mulO1, mulO1ZMod2, h3, sub_eq_add_neg, CharTwo.neg_eq]

private lemma mem_I12_11_iff_mod2 (u : Fin 4 → ℤ) :
    ofCoord basisO1 u ∈ I12_11 ↔ (fun i ↦ (u i : ZMod 2)) ∈ L1_mod2 := by
  constructor
  · rintro ⟨x, hx⟩
    have hx' : ofCoord basisO1 ![2 * x 0 + x 1 + x 2, x 1 + x 2 + 2 * x 3, -x 1, -x 2] =
        ofCoord basisO1 u := by
      rw [← hx]
      ext <;> simp [TauTrack.GrossZagier.ofCoord_O1, ofCoord_I12_11] <;> ring
    have hu := ofCoord_O1_injective hx'
    rw [← hu]
    have hvec : (fun i ↦ ((![2 * x 0 + x 1 + x 2, x 1 + x 2 + 2 * x 3, -x 1, -x 2] i : ℤ) : ZMod 2)) =
        ![(x 1 : ZMod 2) + (x 2 : ZMod 2), (x 1 : ZMod 2) + (x 2 : ZMod 2),
          -(x 1 : ZMod 2), -(x 2 : ZMod 2)] := by
      have h2 : (2 : ZMod 2) = 0 := by decide
      ext i; fin_cases i <;> simp [h2]
    rw [hvec]
    have hdec : ∀ a b : ZMod 2, ![a + b, a + b, -a, -b] ∈ L1_mod2 := by decide
    exact hdec (x 1 : ZMod 2) (x 2 : ZMod 2)
  · intro hu
    have hdec : ∀ w ∈ L1_mod2, w 0 + w 2 + w 3 = 0 ∧ w 1 + w 2 + w 3 = 0 := by decide
    obtain ⟨h0, h1⟩ := hdec _ hu
    have hd0 : (2 : ℤ) ∣ u 0 + u 2 + u 3 := by
      change ((2 : ℕ) : ℤ) ∣ u 0 + u 2 + u 3
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_add]; exact h0
    have hd1 : (2 : ℤ) ∣ u 1 + u 2 + u 3 := by
      change ((2 : ℕ) : ℤ) ∣ u 1 + u 2 + u 3
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_add]; exact h1
    refine ⟨![(u 0 + u 2 + u 3) / 2, -u 2, -u 3, (u 1 + u 2 + u 3) / 2], ?_⟩
    have hx0 : 2 * ((u 0 + u 2 + u 3) / 2) = u 0 + u 2 + u 3 := Int.mul_ediv_cancel' hd0
    have hx3 : 2 * ((u 1 + u 2 + u 3) / 2) = u 1 + u 2 + u 3 := Int.mul_ediv_cancel' hd1
    have hx0q : (2 : ℚ) * (((u 0 + u 2 + u 3) / 2 : ℤ) : ℚ) = u 0 + u 2 + u 3 := by
      exact_mod_cast hx0
    have hx3q : (2 : ℚ) * (((u 1 + u 2 + u 3) / 2 : ℤ) : ℚ) = u 1 + u 2 + u 3 := by
      exact_mod_cast hx3
    ext <;> simp only [ofCoord_I12_11, TauTrack.GrossZagier.ofCoord_O1, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons, Int.cast_neg] <;> linarith

private lemma mem_O1_mul_g0_iff_mod2 (u : Fin 4 → ℤ) :
    (∃ r ∈ O1, r * ofCoord basisO1 ![1, 1, 0, 0] = ofCoord basisO1 u) ↔
      (fun i ↦ (u i : ZMod 2)) ∈ L0_mod2 := by
  constructor
  · rintro ⟨_, ⟨r, rfl⟩, hr⟩
    rw [TauTrack.GrossZagier.ofCoord_mul_O1] at hr
    have hu := ofCoord_O1_injective hr
    rw [← hu]
    have hvec : (fun i ↦ ((TauTrack.GrossZagier.mulO1 r ![1, 1, 0, 0] i : ℤ) : ZMod 2)) =
        mulO1ZMod2 (fun j ↦ (r j : ZMod 2)) ![1, 1, 0, 0] := by
      ext i; exact mulO1_mod_two r ![1, 1, 0, 0] i
    rw [hvec]
    have hdec : ∀ x : Fin 4 → ZMod 2, mulO1ZMod2 x ![1, 1, 0, 0] ∈ L0_mod2 := by decide
    exact hdec _
  · intro hu
    have hdec : ∀ w ∈ L0_mod2, ∃ x : Fin 4 → ZMod 2, mulO1ZMod2 x ![1, 1, 0, 0] = w := by decide
    obtain ⟨x, hx⟩ := hdec _ hu
    let r : Fin 4 → ℤ := fun i ↦ ((x i).val : ℤ)
    have hdiff : ∀ i : Fin 4, (2 : ℤ) ∣ u i - TauTrack.GrossZagier.mulO1 r ![1, 1, 0, 0] i := by
      intro i
      change ((2 : ℕ) : ℤ) ∣ u i - TauTrack.GrossZagier.mulO1 r ![1, 1, 0, 0] i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
      rw [mulO1_mod_two]
      have hrx : (fun j ↦ ((r j : ℤ) : ZMod 2)) = x := by
        ext j; simp [r]
      have h10 : (fun j ↦ ((![1, 1, 0, 0] j : ℤ) : ZMod 2)) = ![1, 1, 0, 0] := by decide
      rw [hrx, h10, hx, sub_self]
    let d : Fin 4 → ℤ := fun i ↦ (u i - TauTrack.GrossZagier.mulO1 r ![1, 1, 0, 0] i) / 2
    let r' : Fin 4 → ℤ := r + TauTrack.GrossZagier.mulO1 d ![1, -1, 0, 0]
    refine ⟨ofCoord basisO1 r', ⟨r', rfl⟩, ?_⟩
    rw [TauTrack.GrossZagier.ofCoord_mul_O1]
    congr 1
    ext i
    have hd2 : 2 * d i = u i - TauTrack.GrossZagier.mulO1 r ![1, 1, 0, 0] i :=
      Int.mul_ediv_cancel' (hdiff i)
    have hmul_eq : TauTrack.GrossZagier.mulO1 r' ![1, 1, 0, 0] i =
        TauTrack.GrossZagier.mulO1 r ![1, 1, 0, 0] i + 2 * d i := by
      fin_cases i <;>
        dsimp [r', TauTrack.GrossZagier.mulO1] <;> ring
    rw [hmul_eq, hd2]; ring

private lemma mem_I12_11_mul_i_iff_mod2 (u : Fin 4 → ℤ) :
    (∃ y ∈ I12_11, y * ofCoord basisO1 ![0, 1, 0, 0] = ofCoord basisO1 u) ↔
      (fun i ↦ (u i : ZMod 2)) ∈ L2_mod2 := by
  have hi2 : ofCoord basisO1 ![0, 1, 0, 0] * ofCoord basisO1 ![0, 1, 0, 0] = -1 := by
    ext <;> simp [TauTrack.GrossZagier.ofCoord_O1]
  have hiff : (∃ y ∈ I12_11, y * ofCoord basisO1 ![0, 1, 0, 0] = ofCoord basisO1 u) ↔
      ofCoord basisO1 (-TauTrack.GrossZagier.mulO1 u ![0, 1, 0, 0]) ∈ I12_11 := by
    constructor
    · rintro ⟨y, hy, hyu⟩
      have hy_eq : y = -(ofCoord basisO1 u * ofCoord basisO1 ![0, 1, 0, 0]) := by
        calc y = y * (ofCoord basisO1 ![0, 1, 0, 0] * ofCoord basisO1 ![0, 1, 0, 0]) * (-1) := by
                rw [hi2, mul_neg_one, mul_neg_one, neg_neg]
          _ = -((y * ofCoord basisO1 ![0, 1, 0, 0]) * ofCoord basisO1 ![0, 1, 0, 0]) := by
                rw [mul_neg_one, ← mul_assoc]
          _ = -(ofCoord basisO1 u * ofCoord basisO1 ![0, 1, 0, 0]) := by rw [hyu]
      rw [TauTrack.GrossZagier.ofCoord_mul_O1] at hy_eq
      have hneg : ofCoord basisO1 (-TauTrack.GrossZagier.mulO1 u ![0, 1, 0, 0]) =
          -ofCoord basisO1 (TauTrack.GrossZagier.mulO1 u ![0, 1, 0, 0]) := by
        ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring
      rw [hneg, ← hy_eq]; exact hy
    · intro hmem
      refine ⟨ofCoord basisO1 (-TauTrack.GrossZagier.mulO1 u ![0, 1, 0, 0]), hmem, ?_⟩
      have hneg : ofCoord basisO1 (-TauTrack.GrossZagier.mulO1 u ![0, 1, 0, 0]) =
          -(ofCoord basisO1 u * ofCoord basisO1 ![0, 1, 0, 0]) := by
        rw [TauTrack.GrossZagier.ofCoord_mul_O1]
        ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring
      rw [hneg, neg_mul, mul_assoc, hi2, mul_neg_one, neg_neg]
  rw [hiff, mem_I12_11_iff_mod2]
  have hvec : (fun i ↦ (((-TauTrack.GrossZagier.mulO1 u ![0, 1, 0, 0]) i : ℤ) : ZMod 2)) =
      mulO1ZMod2 (fun j ↦ (u j : ZMod 2)) ![0, 1, 0, 0] := by
    ext i
    change ((-(TauTrack.GrossZagier.mulO1 u ![0, 1, 0, 0] i) : ℤ) : ZMod 2) = _
    rw [Int.cast_neg, CharTwo.neg_eq, mulO1_mod_two]; rfl
  rw [hvec]
  have hdec : ∀ x : Fin 4 → ZMod 2, (mulO1ZMod2 x ![0, 1, 0, 0] ∈ L1_mod2 ↔ x ∈ L2_mod2) := by
    decide
  exact hdec _

private def modP (p : ℕ) : (Fin 4 → ℤ) →+ (Fin 4 → ZMod p) where
  toFun u i := (u i : ZMod p)
  map_zero' := by ext i; simp
  map_add' _ _ := by ext i; simp

private lemma ker_modP (p : ℕ) (_hp : 0 < p) :
    (modP p).ker = (nsmulAddMonoidHom p).range := by
  ext u
  simp only [AddMonoidHom.mem_ker, modP, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
  constructor
  · intro hu
    have hdvd : ∀ i : Fin 4, (p : ℤ) ∣ u i := fun i ↦ by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact congrFun hu i
    refine ⟨fun i ↦ u i / (p : ℤ), ?_⟩
    ext i
    simp only [Pi.smul_apply, nsmul_eq_mul]
    rw [mul_comm, Int.ediv_mul_cancel (hdvd i)]
  · rintro ⟨w, rfl⟩
    ext i
    simp

private lemma map_modP_submodule (p : ℕ) [NeZero p] (J : AddSubgroup (Fin 4 → ℤ))
    (hJ_mul : ∀ s u : Fin 4 → ℤ, u ∈ J → TauTrack.GrossZagier.mulO1 s u ∈ J) :
    ∀ g : Fin 4, ∀ x ∈ J.map (modP p), mulO1Mod p (Pi.single g 1) x ∈ J.map (modP p) := by
  intro g x hx
  obtain ⟨u, huJ, rfl⟩ := hx
  refine ⟨TauTrack.GrossZagier.mulO1 (Pi.single g 1) u, hJ_mul _ _ huJ, ?_⟩
  have hv1 : (((1 : ZMod p).val : ℤ) : ZMod p) = 1 := by simp
  have hvu : ∀ j, (((u j : ZMod p).val : ℤ) : ZMod p) = (u j : ZMod p) :=
    fun j ↦ by simp
  ext i
  fin_cases g <;> fin_cases i <;>
    simp [modP, mulO1Mod, TauTrack.GrossZagier.mulO1]

private lemma card_map_modP (p : ℕ) (J : AddSubgroup (Fin 4 → ℤ)) :
    Nat.card (J.map (modP p)) = ((modP p).ker.addSubgroupOf J).index := by
  let f : J →+ (Fin 4 → ZMod p) := (modP p).comp J.subtype
  have hrange : f.range = J.map (modP p) := by
    ext x; simp [f, AddMonoidHom.mem_range, AddSubgroup.mem_map]
  have hker : f.ker = (modP p).ker.addSubgroupOf J := by
    ext ⟨u, hu⟩; simp [f, AddSubgroup.mem_addSubgroupOf]
  rw [← hrange, ← hker]
  exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv).symm

private lemma comap_two_mulO1 (J : AddSubgroup (Fin 4 → ℤ))
    (hJ_mul : ∀ s u : Fin 4 → ℤ, u ∈ J → TauTrack.GrossZagier.mulO1 s u ∈ J) :
    ∀ s u : Fin 4 → ℤ, u ∈ J.comap (nsmulAddMonoidHom 2) →
      TauTrack.GrossZagier.mulO1 s u ∈ J.comap (nsmulAddMonoidHom 2) := by
  intro s u hu
  change 2 • TauTrack.GrossZagier.mulO1 s u ∈ J
  rw [show 2 • TauTrack.GrossZagier.mulO1 s u = TauTrack.GrossZagier.mulO1 s (2 • u) from by
    ext i; fin_cases i <;> simp [TauTrack.GrossZagier.mulO1] <;> ring]
  exact hJ_mul s (2 • u) hu

private lemma index_comap_two (J : AddSubgroup (Fin 4 → ℤ)) (k : ℕ) :
    ((nsmulAddMonoidHom k).range.addSubgroupOf (J.comap (nsmulAddMonoidHom 2))).index =
      ((nsmulAddMonoidHom (2 * k)).range.addSubgroupOf ((modP 2).ker ⊓ J)).index := by
  let K := (nsmulAddMonoidHom (2 * k)).range.addSubgroupOf ((modP 2).ker ⊓ J)
  let f : (J.comap (nsmulAddMonoidHom 2)) →+ (↥((modP 2).ker ⊓ J) ⧸ K) :=
    (QuotientAddGroup.mk' K).comp
      { toFun := fun ⟨u, hu⟩ ↦ ⟨2 • u, by
          refine ⟨?_, hu⟩
          rw [ker_modP 2 (by norm_num)]
          exact ⟨u, rfl⟩⟩
        map_zero' := Subtype.ext (by simp)
        map_add' := fun a b ↦ Subtype.ext (by simp) }
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨⟨w, hw3, hwJ⟩, rfl⟩ := QuotientAddGroup.mk'_surjective K q
    rw [ker_modP 2 (by norm_num)] at hw3
    obtain ⟨u, rfl⟩ := hw3
    exact ⟨⟨u, hwJ⟩, rfl⟩
  have hker : f.ker = (nsmulAddMonoidHom k).range.addSubgroupOf (J.comap (nsmulAddMonoidHom 2)) := by
    ext ⟨u, hu⟩
    simp only [AddMonoidHom.mem_ker, f, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, K,
      AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      ext i
      have h1 := congrFun hz i
      have h1' : (2 : ℤ) * ((k : ℤ) * z i) = 2 * u i := by
        simp only [Pi.smul_apply, nsmul_eq_mul] at h1
        push_cast at h1
        linarith
      exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h1'
    · rintro ⟨z, rfl⟩
      refine ⟨z, ?_⟩
      ext i; simp [nsmul_eq_mul]; ring
  rw [← hker]
  exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj).toEquiv

private lemma relIndex_ker_inf_mul (J : AddSubgroup (Fin 4 → ℤ)) (p m : ℕ) (hp : 0 < p)
    (hpm_le : (nsmulAddMonoidHom (p * m)).range ≤ J) :
    ((nsmulAddMonoidHom (p * m)).range.addSubgroupOf ((modP p).ker ⊓ J)).index *
        Nat.card (J.map (modP p)) =
      ((nsmulAddMonoidHom (p * m)).range.addSubgroupOf J).index := by
  have hle_ker : (nsmulAddMonoidHom (p * m)).range ≤ (modP p).ker ⊓ J := by
    refine le_inf ?_ hpm_le
    rw [ker_modP p hp]
    rintro _ ⟨w, rfl⟩; refine ⟨m • w, ?_⟩; ext i; simp [nsmul_eq_mul]; ring
  let K := ((modP p).ker ⊓ J).addSubgroupOf J
  have hmul := AddSubgroup.relIndex_mul_index (show (nsmulAddMonoidHom (p * m)).range.addSubgroupOf J ≤ K
    from fun ⟨u, hu⟩ h ↦ ⟨(hle_ker h).1, hu⟩)
  have hK_idx : K.index = Nat.card (J.map (modP p)) := by
    rw [card_map_modP p J]
    congr 1
    ext ⟨u, hu⟩
    simp [K, AddSubgroup.mem_addSubgroupOf]
  have hrel_eq : ((nsmulAddMonoidHom (p * m)).range.addSubgroupOf J).relIndex K =
      ((nsmulAddMonoidHom (p * m)).range.addSubgroupOf ((modP p).ker ⊓ J)).index := by
    let e : ↥((modP p).ker ⊓ J) ≃+ ↥K :=
      { toFun := fun ⟨u, hu⟩ ↦ ⟨⟨u, hu.2⟩, hu⟩
        invFun := fun ⟨⟨u, huJ⟩, hu⟩ ↦ ⟨u, hu⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    let f : ↥((modP p).ker ⊓ J) →+
        (↥K ⧸ ((nsmulAddMonoidHom (p * m)).range.addSubgroupOf J).addSubgroupOf K) :=
      (QuotientAddGroup.mk' _).comp e.toAddMonoidHom
    have hsurj : Function.Surjective f := fun q ↦ by
      obtain ⟨k, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
      exact ⟨e.symm k, by simp [f]⟩
    have hker : f.ker = (nsmulAddMonoidHom (p * m)).range.addSubgroupOf ((modP p).ker ⊓ J) := by
      ext ⟨u, hu⟩
      simp only [AddMonoidHom.mem_ker, f, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      rfl
    rw [← hker]
    exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj).toEquiv).symm
  rw [← hrel_eq, ← hK_idx]; exact hmul

private lemma no_leftO1_index_two_2 (J : AddSubgroup (Fin 4 → ℤ))
    (hJ_mul : ∀ s u : Fin 4 → ℤ, u ∈ J → TauTrack.GrossZagier.mulO1 s u ∈ J)
    (_h2_le : (nsmulAddMonoidHom 2).range ≤ J) :
    ((nsmulAddMonoidHom 2).range.addSubgroupOf J).index ≠ 2 := by
  intro hidx
  have hcard : Nat.card (J.map (modP 2)) = 2 := by
    rw [card_map_modP, ker_modP 2 (by norm_num)]; exact hidx
  exact (o1Mod2_card_ne_two_eight (J.map (modP 2)) (map_modP_submodule 2 J hJ_mul)).1 hcard

private lemma no_leftO1_index_two_4 (J : AddSubgroup (Fin 4 → ℤ))
    (hJ_mul : ∀ s u : Fin 4 → ℤ, u ∈ J → TauTrack.GrossZagier.mulO1 s u ∈ J)
    (h4_le : (nsmulAddMonoidHom 4).range ≤ J) :
    ((nsmulAddMonoidHom 4).range.addSubgroupOf J).index ≠ 2 := by
  intro hidx
  have hmul := relIndex_ker_inf_mul J 2 2 (by norm_num) h4_le
  rw [hidx] at hmul
  have hne2 : Nat.card (J.map (modP 2)) ≠ 2 :=
    (o1Mod2_card_ne_two_eight _ (map_modP_submodule 2 J hJ_mul)).1
  have hdvd2 : Nat.card (J.map (modP 2)) ∣ 2 := ⟨_, by rw [mul_comm, hmul]⟩
  have hpos : 0 < Nat.card (J.map (modP 2)) := Nat.card_pos
  have hle2 : Nat.card (J.map (modP 2)) ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
  have h1 : Nat.card (J.map (modP 2)) = 1 := by interval_cases h : Nat.card (J.map (modP 2)) <;> simp_all
  rw [h1, mul_one, ← index_comap_two J 2] at hmul
  have h2_le' : (nsmulAddMonoidHom 2).range ≤ J.comap (nsmulAddMonoidHom 2) := by
    rintro _ ⟨w, rfl⟩; change 2 • (2 • w) ∈ J
    exact h4_le ⟨w, by ext i; simp [nsmul_eq_mul]; ring⟩
  exact no_leftO1_index_two_2 _ (comap_two_mulO1 J hJ_mul) h2_le' hmul

private lemma no_leftO1_index_six (J : AddSubgroup (Fin 4 → ℤ))
    (hJ_mul : ∀ s u : Fin 4 → ℤ, u ∈ J → TauTrack.GrossZagier.mulO1 s u ∈ J)
    (h6_le : (nsmulAddMonoidHom 6).range ≤ J) :
    ((nsmulAddMonoidHom 6).range.addSubgroupOf J).index ≠ 6 := by
  intro hidx
  have hmul := relIndex_ker_inf_mul J 3 2 (by norm_num) h6_le
  rw [hidx] at hmul
  let S₃ := J.map (modP 3)
  let A := ((nsmulAddMonoidHom 6).range.addSubgroupOf ((modP 3).ker ⊓ J)).index
  change A * Nat.card S₃ = 6 at hmul
  have hA_dvd16 : A ∣ 16 := by
    let g : ↥((modP 3).ker ⊓ J) →+ (Fin 4 → ZMod 2) :=
      (modP 2).comp ((modP 3).ker ⊓ J).subtype
    have hg_ker : g.ker = (nsmulAddMonoidHom 6).range.addSubgroupOf ((modP 3).ker ⊓ J) := by
      ext ⟨u, hu3, huJ⟩
      simp only [AddMonoidHom.mem_ker, g, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
        AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
      rw [ker_modP 3 (by norm_num)] at hu3
      obtain ⟨w, hw⟩ := hu3
      simp only [nsmulAddMonoidHom_apply] at hw
      subst hw
      constructor
      · intro hw2
        have hdvd2 : ∀ i : Fin 4, (2 : ℤ) ∣ w i := fun i ↦ by
          change ((2 : ℕ) : ℤ) ∣ w i
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have h1 := congrFun hw2 i
          simp only [modP, AddMonoidHom.coe_mk, ZeroHom.coe_mk, nsmul_eq_mul,
            Pi.zero_apply] at h1
          have h31 : (3 : ZMod 2) = 1 := by decide
          simpa [h31] using h1
        refine ⟨fun i ↦ w i / 2, ?_⟩
        ext i; simp only [Pi.smul_apply, nsmul_eq_mul]
        have h := Int.mul_ediv_cancel' (hdvd2 i)
        push_cast
        rw [show (6 : ℤ) * (w i / 2) = 3 * (2 * (w i / 2)) from by ring, h]
      · rintro ⟨z, hz⟩
        ext i
        have h1 := congrFun hz i
        have h1' : (3 : ℤ) * (2 * z i) = 3 * w i := by
          simp only [Pi.smul_apply, nsmul_eq_mul] at h1
          push_cast at h1
          linarith
        have hw2 : (2 : ℤ) ∣ w i := ⟨z i, mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) h1'.symm⟩
        simp only [modP, AddMonoidHom.coe_mk, ZeroHom.coe_mk, nsmul_eq_mul,
          Pi.zero_apply]
        change ((2 : ℕ) : ℤ) ∣ w i at hw2
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hw2
        simp [hw2]
    have hcard_dvd : Nat.card (↥((modP 3).ker ⊓ J) ⧸ g.ker) ∣ 16 := by
      have h1 : Nat.card (↥((modP 3).ker ⊓ J) ⧸ g.ker) = Nat.card g.range :=
        Nat.card_congr (QuotientAddGroup.quotientKerEquivRange g).toEquiv
      rw [h1]
      have h2 : Nat.card g.range ∣ Nat.card (Fin 4 → ZMod 2) :=
        Subgroup.card_subgroup_dvd_card g.range.toSubgroup
      simpa [ZMod.card] using h2
    rwa [hg_ker] at hcard_dvd
  have hA_dvd6 : A ∣ 6 := ⟨Nat.card S₃, hmul.symm⟩
  have hA_dvd2 : A ∣ 2 := by
    have := Nat.dvd_gcd hA_dvd6 hA_dvd16
    rwa [show Nat.gcd 6 16 = 2 from by decide] at this
  have hS₃_dvd81 : Nat.card S₃ ∣ 81 := by
    have h2 : Nat.card S₃ ∣ Nat.card (Fin 4 → ZMod 3) :=
      Subgroup.card_subgroup_dvd_card S₃.toSubgroup
    simpa [ZMod.card] using h2
  have hA_pos : 0 < A := by
    by_contra h0
    have hA0 : A = 0 := by omega
    rw [hA0, zero_mul] at hmul
    exact absurd hmul (by norm_num)
  have hA_le2 : A ≤ 2 := Nat.le_of_dvd (by norm_num) hA_dvd2
  have hS₃_3 : Nat.card S₃ = 3 := by
    interval_cases hA : A
    · rw [one_mul] at hmul; rw [hmul] at hS₃_dvd81; omega
    · omega
  exact o1Mod_card_ne_357 3 (by simp) S₃ (map_modP_submodule 3 J hJ_mul) hS₃_3

private lemma no_leftO1_index_eight (J : AddSubgroup (Fin 4 → ℤ))
    (hJ_mul : ∀ s u : Fin 4 → ℤ, u ∈ J → TauTrack.GrossZagier.mulO1 s u ∈ J)
    (h8_le : (nsmulAddMonoidHom 8).range ≤ J) :
    ((nsmulAddMonoidHom 8).range.addSubgroupOf J).index ≠ 8 := by
  intro hidx
  have hmul := relIndex_ker_inf_mul J 2 4 (by norm_num) h8_le
  rw [hidx] at hmul
  have hne28 := o1Mod2_card_ne_two_eight (J.map (modP 2)) (map_modP_submodule 2 J hJ_mul)
  have hdvd8 : Nat.card (J.map (modP 2)) ∣ 8 := ⟨_, by rw [mul_comm, hmul]⟩
  have hpos : 0 < Nat.card (J.map (modP 2)) := Nat.card_pos
  have hle8 : Nat.card (J.map (modP 2)) ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd8
  have h14 : Nat.card (J.map (modP 2)) = 1 ∨ Nat.card (J.map (modP 2)) = 4 := by
    interval_cases h : Nat.card (J.map (modP 2)) <;> simp_all
  let J₄' := J.comap (nsmulAddMonoidHom 2)
  have hJ₄'_mul := comap_two_mulO1 J hJ_mul
  have h4_le_J₄' : (nsmulAddMonoidHom 4).range ≤ J₄' := by
    rintro _ ⟨w, rfl⟩; change 2 • (4 • w) ∈ J
    exact h8_le ⟨w, by ext i; simp [nsmul_eq_mul]; ring⟩
  rcases h14 with h1 | h4
  · rw [h1, mul_one, ← index_comap_two J 4] at hmul
    have hmul' := relIndex_ker_inf_mul J₄' 2 2 (by norm_num) h4_le_J₄'
    rw [hmul] at hmul'
    have hne28' := o1Mod2_card_ne_two_eight (J₄'.map (modP 2)) (map_modP_submodule 2 J₄' hJ₄'_mul)
    have hdvd8' : Nat.card (J₄'.map (modP 2)) ∣ 8 := ⟨_, by rw [mul_comm, hmul']⟩
    have hpos' : 0 < Nat.card (J₄'.map (modP 2)) := Nat.card_pos
    have hle8' : Nat.card (J₄'.map (modP 2)) ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd8'
    have h14' : Nat.card (J₄'.map (modP 2)) = 1 ∨ Nat.card (J₄'.map (modP 2)) = 4 := by
      interval_cases h : Nat.card (J₄'.map (modP 2)) <;> simp_all
    let J₂' := J₄'.comap (nsmulAddMonoidHom 2)
    have hJ₂'_mul := comap_two_mulO1 J₄' hJ₄'_mul
    rcases h14' with h1' | h4'
    · rw [h1', mul_one, ← index_comap_two J₄' 2] at hmul'
      have hcard8 : Nat.card (J₂'.map (modP 2)) = 8 := by
        rw [card_map_modP, ker_modP 2 (by norm_num)]; exact hmul'
      exact (o1Mod2_card_ne_two_eight _ (map_modP_submodule 2 J₂' hJ₂'_mul)).2 hcard8
    · rw [h4'] at hmul'
      have h2_eq : ((nsmulAddMonoidHom 4).range.addSubgroupOf ((modP 2).ker ⊓ J₄')).index = 2 :=
        Nat.mul_right_cancel (by norm_num : 0 < 4) (hmul'.trans (by norm_num))
      rw [← index_comap_two J₄' 2] at h2_eq
      have h2_le' : (nsmulAddMonoidHom 2).range ≤ J₂' := by
        rintro _ ⟨w, rfl⟩; change 2 • (2 • w) ∈ J₄'
        exact h4_le_J₄' ⟨w, by ext i; simp [nsmul_eq_mul]; ring⟩
      exact no_leftO1_index_two_2 J₂' hJ₂'_mul h2_le' h2_eq
  · rw [h4] at hmul
    have h2_eq : ((nsmulAddMonoidHom 8).range.addSubgroupOf ((modP 2).ker ⊓ J)).index = 2 :=
      Nat.mul_right_cancel (by norm_num : 0 < 4) (hmul.trans (by norm_num))
    rw [← index_comap_two J 4] at h2_eq
    exact no_leftO1_index_two_4 J₄' hJ₄'_mul h4_le_J₄' h2_eq

private lemma leftO1_index_four_le_ker (J : AddSubgroup (Fin 4 → ℤ))
    (hJ_mul : ∀ s u : Fin 4 → ℤ, u ∈ J → TauTrack.GrossZagier.mulO1 s u ∈ J)
    (h4_le : (nsmulAddMonoidHom 4).range ≤ J)
    (hidx : ((nsmulAddMonoidHom 4).range.addSubgroupOf J).index = 4) :
    J ≤ (modP 2).ker := by
  have hmul := relIndex_ker_inf_mul J 2 2 (by norm_num) h4_le
  rw [hidx] at hmul
  let S₂ := J.map (modP 2)
  have hne2 : Nat.card S₂ ≠ 2 :=
    (o1Mod2_card_ne_two_eight S₂ (map_modP_submodule 2 J hJ_mul)).1
  have hdvd4 : Nat.card S₂ ∣ 4 := ⟨_, by rw [mul_comm, hmul]⟩
  have hne4 : Nat.card S₂ ≠ 4 := by
    intro h4
    rw [h4] at hmul
    have hidx1 : ((nsmulAddMonoidHom 4).range.addSubgroupOf ((modP 2).ker ⊓ J)).index = 1 :=
      Nat.mul_right_cancel (by norm_num : 0 < 4) (hmul.trans (by norm_num))
    have hsub_eq : (nsmulAddMonoidHom 4).range.addSubgroupOf ((modP 2).ker ⊓ J) = ⊤ :=
      AddSubgroup.index_eq_one.mp hidx1
    have hS₂_ne1 : Nat.card S₂ ≠ 1 := by omega
    have hS₂_nontriv : ¬ ∀ y ∈ S₂, y = 0 := by
      intro hall; apply hS₂_ne1
      have hbot : S₂ = ⊥ := by
        ext y; simp only [AddSubgroup.mem_bot]
        exact ⟨hall y, fun h0 ↦ h0 ▸ S₂.zero_mem⟩
      rw [hbot]; exact Nat.card_unique
    push Not at hS₂_nontriv
    obtain ⟨y, hyS, hy0⟩ := hS₂_nontriv
    obtain ⟨w, hwJ, rfl⟩ := hyS
    have h2w_mem : (⟨2 • w, by rw [ker_modP 2 (by norm_num)]; exact ⟨w, rfl⟩,
        J.nsmul_mem hwJ 2⟩ : ↥((modP 2).ker ⊓ J)) ∈
        (nsmulAddMonoidHom 4).range.addSubgroupOf ((modP 2).ker ⊓ J) := by
      rw [hsub_eq]; trivial
    obtain ⟨z, hz⟩ := h2w_mem
    have hw2z : w = 2 • z := by
      ext i
      have h1 : (4 : ℤ) * z i = 2 * w i := by
        have := congrFun hz i
        change (4 : ℤ) * z i = 2 * w i at this
        exact this
      have h2 : (2 : ℤ) * (2 * z i) = 2 * w i := by linarith
      exact (mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h2).symm
    apply hy0
    rw [hw2z, map_nsmul]
    ext i
    simp [modP, nsmul_eq_mul, show (2 : ZMod 2) = 0 from by decide]
  have hpos : 0 < Nat.card S₂ := Nat.card_pos
  have hle4 : Nat.card S₂ ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd4
  have hS₂_one : Nat.card S₂ = 1 := by interval_cases h : Nat.card S₂ <;> simp_all
  have hS₂_bot : S₂ = ⊥ := by
    have := (Nat.card_eq_one_iff_unique.mp hS₂_one).1
    ext x; simp only [AddSubgroup.mem_bot]
    exact ⟨fun hx ↦ congrArg Subtype.val (Subsingleton.elim ⟨x, hx⟩ 0), fun h0 ↦ h0 ▸ S₂.zero_mem⟩
  intro w hw
  have hmem : modP 2 w ∈ S₂ := ⟨w, hw, rfl⟩
  rwa [hS₂_bot, AddSubgroup.mem_bot] at hmem

/-- Every nonzero left `O₁`-ideal in `O₁` is right-equivalent to `O₁` or `I₁₂`. -/
theorem leftIdeal_O1_two_classes (I : AddSubgroup B11) (hI_le : I ≤ O1.toAddSubgroup)
    (hI_mul : ∀ r ∈ O1, ∀ x ∈ I, r * x ∈ I) (hI_ne : I ≠ ⊥) :
    (∃ x : B11, x ≠ 0 ∧ I = O1.toAddSubgroup.map (AddMonoidHom.mulRight x)) ∨
    (∃ x : B11, x ≠ 0 ∧ I = I12_11.map (AddMonoidHom.mulRight x)) := by
  let I_coord : AddSubgroup (Fin 4 → ℤ) :=
    (I.addSubgroupOf O1.toAddSubgroup).map coordO1Equiv.symm.toAddMonoidHom
  obtain ⟨v, hv0, hvI, hrel⟩ := minkowski_O1 I hI_le hI_mul hI_ne
  let x₀ : B11 := ofCoord basisO1 v
  have hx₀0 : x₀ ≠ 0 := fun h0 ↦
    hv0 (ofCoord_O1_injective (by simpa [x₀, TauTrack.GrossZagier.ofCoord_O1] using h0))
  have hx₀I : x₀ ∈ I := hvI
  have hI_coord_eq : ∀ u : Fin 4 → ℤ, u ∈ I_coord ↔ ofCoord basisO1 u ∈ I := by
    intro u
    constructor
    · rintro ⟨⟨x, hxO1⟩, hxI, hxu⟩
      have hxu' : ofCoord basisO1 u = x := by
        have := congrArg (fun t ↦ (coordO1Equiv t : B11)) hxu
        simpa [coordO1Equiv, coordO1Hom] using this.symm
      exact hxu' ▸ hxI
    · intro huI
      refine ⟨⟨ofCoord basisO1 u, ⟨u, rfl⟩⟩, huI, coordO1Equiv.symm_apply_eq.mpr rfl⟩
  have hsub_le : (leftMulO1Hom v).range ≤ I_coord := by
    rintro _ ⟨u, rfl⟩
    rw [hI_coord_eq, leftMulO1Hom_eq]
    exact hI_mul _ ⟨u, rfl⟩ x₀ hx₀I
  let d : ℕ := (leftMulO1Hom v).range.relIndex I_coord
  have hd_lt : d < 9 := hrel
  have hd_pos : 0 < d := by
    have hmul := AddSubgroup.relIndex_mul_index hsub_le
    have hx0_nrd : 0 < nrd x₀ := nrd_pos_B11 hx₀0
    by_contra h0
    have hd0 : (leftMulO1Hom v).range.relIndex I_coord = 0 := by omega
    rw [hd0, zero_mul] at hmul
    have hev : ∃ m : ℤ, 2 * nrd x₀ = 2 * m := by
      refine ⟨v 0 ^ 2 + v 1 ^ 2 + 3 * v 2 ^ 2 + 3 * v 3 ^ 2 + v 0 * v 2 + v 1 * v 3, ?_⟩
      simp [x₀, nrd, TauTrack.GrossZagier.ofCoord_O1]; ring
    obtain ⟨m, hm⟩ := hev
    have hnm : nrd x₀ = m := by linarith
    have hm_pos : 0 < m := by exact_mod_cast hnm ▸ hx0_nrd
    let q : ℕ := m.toNat
    have hq_pos : 0 < q := Int.lt_toNat.mpr hm_pos
    have hns : ∀ u : Fin 4 → ℤ, q • u ∈ (leftMulO1Hom v).range := by
      intro u
      refine ⟨TauTrack.GrossZagier.mulO1 u ![v 0 + v 2, -v 1, -v 2, -v 3], ?_⟩
      apply ofCoord_O1_injective
      have hvs : ofCoord basisO1 ![v 0 + v 2, -v 1, -v 2, -v 3] = star x₀ := by
        ext <;> simp [x₀, TauTrack.GrossZagier.ofCoord_O1] <;> ring
      have hsq : star x₀ * x₀ = ⟨nrd x₀, 0, 0, 0⟩ := by
        ext <;> simp [nrd] <;> ring
      rw [leftMulO1Hom_eq, ← TauTrack.GrossZagier.ofCoord_mul_O1, hvs, mul_assoc, hsq, hnm]
      have hm_nat : (m : ℚ) = (q : ℚ) := by
        exact_mod_cast (Int.toNat_of_nonneg hm_pos.le).symm
      rw [hm_nat]
      ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring
    have hfin : (leftMulO1Hom v).range.FiniteIndex := by
      let f : (Fin 4 → ZMod q) → ((Fin 4 → ℤ) ⧸ (leftMulO1Hom v).range) :=
        fun r ↦ QuotientAddGroup.mk' _ (fun i ↦ (r i).val)
      have : NeZero q := ⟨hq_pos.ne'⟩
      have hsurj : Function.Surjective f := by
        intro z
        obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
        refine ⟨fun i ↦ (u i : ZMod q), ?_⟩
        dsimp only [f]
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
        have hdiff : (-(fun i ↦ ((u i : ZMod q).val : ℤ)) + u) =
            q • (fun i ↦ (u i - ((u i : ZMod q).val : ℤ)) / (q : ℤ)) := by
          ext i
          have hdvd : (q : ℤ) ∣ u i - ((u i : ZMod q).val : ℤ) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast; rw [ZMod.natCast_zmod_val, sub_self]
          simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, nsmul_eq_mul]
          rw [Int.mul_ediv_cancel' hdvd]; ring
        rw [hdiff]
        exact hns _
      have : Finite ((Fin 4 → ℤ) ⧸ (leftMulO1Hom v).range) := Finite.of_surjective f hsurj
      exact ⟨Nat.card_pos.ne'⟩
    exact hfin.index_ne_zero hmul.symm
  let φ (k : ℕ) : (Fin 4 → ℤ) →+ B11 :=
    { toFun := fun u ↦ (k : ℚ)⁻¹ • (ofCoord basisO1 u * x₀)
      map_zero' := by simp [TauTrack.GrossZagier.ofCoord_O1]
      map_add' := fun a b ↦ by ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring }
  have hφ_inj : ∀ k : ℕ, 0 < k → Function.Injective (φ k) := by
    intro k hk
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hk0 : (k : ℚ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hk.ne')
    have h1 : ofCoord basisO1 u * x₀ = 0 := (smul_eq_zero.mp hu).resolve_left hk0
    have h2 : ofCoord basisO1 u * (x₀ * star x₀) = 0 := by rw [← mul_assoc, h1, zero_mul]
    have hsq : x₀ * star x₀ = ⟨nrd x₀, 0, 0, 0⟩ := by ext <;> simp [nrd] <;> ring
    rw [hsq] at h2
    have hn0 : nrd x₀ ≠ 0 := (nrd_pos_B11 hx₀0).ne'
    have hu0 : ofCoord basisO1 u = 0 := by
      have hre := congrArg QuaternionAlgebra.re h2
      have himI := congrArg QuaternionAlgebra.imI h2
      have himJ := congrArg QuaternionAlgebra.imJ h2
      have himK := congrArg QuaternionAlgebra.imK h2
      simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
        QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_zero,
        QuaternionAlgebra.imI_zero, QuaternionAlgebra.imJ_zero,
        QuaternionAlgebra.imK_zero, mul_zero, add_zero, zero_add, sub_zero] at hre himI himJ himK
      ext
      · exact (mul_eq_zero.mp hre).resolve_right hn0
      · exact (mul_eq_zero.mp himI).resolve_right hn0
      · exact (mul_eq_zero.mp himJ).resolve_right hn0
      · exact (mul_eq_zero.mp himK).resolve_right hn0
    exact ofCoord_O1_injective (by simpa [TauTrack.GrossZagier.ofCoord_O1] using hu0)
  let J_d : AddSubgroup (Fin 4 → ℤ) := I.comap (φ d)
  have hJ_mul : ∀ (k : ℕ) (s u : Fin 4 → ℤ),
      u ∈ I.comap (φ k) → TauTrack.GrossZagier.mulO1 s u ∈ I.comap (φ k) := by
    intro k s u hu
    change φ k (TauTrack.GrossZagier.mulO1 s u) ∈ I
    have hmul_eq : φ k (TauTrack.GrossZagier.mulO1 s u) = ofCoord basisO1 s * φ k u := by
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← TauTrack.GrossZagier.ofCoord_mul_O1,
        mul_assoc, Algebra.mul_smul_comm]
    rw [hmul_eq]
    exact hI_mul _ ⟨s, rfl⟩ _ hu
  have hJ_nsmul : ∀ k : ℕ, 0 < k → ∀ u : Fin 4 → ℤ, k • u ∈ I.comap (φ k) := by
    intro k hk u
    change φ k (k • u) ∈ I
    have h1 : φ k (k • u) = ofCoord basisO1 u * x₀ := by
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_nsmul]
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hk0, one_smul]
    rw [h1]
    exact hI_mul _ ⟨u, rfl⟩ _ hx₀I
  have hd_mul : ∀ w ∈ I_coord, d • w ∈ (leftMulO1Hom v).range :=
    fun w hw ↦ AddSubgroup.nsmul_index_mem (H := (leftMulO1Hom v).range.addSubgroupOf I_coord) ⟨w, hw⟩
  have hJ_map : J_d.map (φ d) = I := by
    ext y
    simp only [AddSubgroup.mem_map, J_d, AddSubgroup.mem_comap]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hyI
      obtain ⟨w, hw⟩ := hI_le hyI
      have hwI : w ∈ I_coord := (hI_coord_eq w).mpr (hw ▸ hyI)
      obtain ⟨u, hu⟩ := hd_mul w hwI
      have hφu : φ d u = y := by
        simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        have h1 : ofCoord basisO1 u * x₀ = (d : ℚ) • y := by
          rw [← leftMulO1Hom_eq, hu, ← hw]
          ext <;> simp [TauTrack.GrossZagier.ofCoord_O1, nsmul_eq_mul] <;> ring
        have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        rw [h1, smul_smul, inv_mul_cancel₀ hd0, one_smul]
      exact ⟨u, hφu ▸ hyI, hφu⟩
  have hJ_idx : ((nsmulAddMonoidHom d).range.addSubgroupOf J_d).index = d := by
    let Q := I_coord ⧸ (leftMulO1Hom v).range.addSubgroupOf I_coord
    let f : J_d →+ Q :=
      (QuotientAddGroup.mk' _).comp
        { toFun := fun ⟨u, hu⟩ ↦ ⟨coordO1Equiv.symm ⟨φ d u, hI_le hu⟩, by
            rw [hI_coord_eq]
            have hmem := congrArg Subtype.val (coordO1Equiv.apply_symm_apply ⟨φ d u, hI_le hu⟩)
            change ofCoord basisO1 (coordO1Equiv.symm ⟨φ d u, hI_le hu⟩) = φ d u at hmem
            rw [hmem]; exact hu⟩
          map_zero' := Subtype.ext (by simp [φ, TauTrack.GrossZagier.ofCoord_O1])
          map_add' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (by
            have h1 : (⟨φ d (a + b), hI_le (J_d.add_mem ha hb)⟩ : O1.toAddSubgroup) =
                ⟨φ d a, hI_le ha⟩ + ⟨φ d b, hI_le hb⟩ := Subtype.ext (map_add (φ d) a b)
            dsimp only
            rw [h1, map_add]; rfl) }
    have hsurj : Function.Surjective f := by
      intro q
      obtain ⟨⟨w, hw⟩, hq⟩ := QuotientAddGroup.mk'_surjective _ q
      rw [← hq]
      have hyI : ofCoord basisO1 w ∈ I := (hI_coord_eq w).mp hw
      obtain ⟨u, hu, huw⟩ := hJ_map.symm ▸ hyI
      refine ⟨⟨u, hu⟩, congrArg (QuotientAddGroup.mk' _) (Subtype.ext ?_)⟩
      apply coordO1Equiv.injective
      ext1
      have hmem := congrArg Subtype.val (coordO1Equiv.apply_symm_apply ⟨φ d u, hI_le hu⟩)
      change ofCoord basisO1 (coordO1Equiv.symm ⟨φ d u, hI_le hu⟩) = φ d u at hmem
      exact hmem.trans huw
    have hker : f.ker = (nsmulAddMonoidHom d).range.addSubgroupOf J_d := by
      ext ⟨u, hu⟩
      rw [AddMonoidHom.mem_ker]
      dsimp only [f]
      rw [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      simp only [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
      change (∃ z, leftMulO1Hom v z = coordO1Equiv.symm ⟨φ d u, hI_le hu⟩) ↔ ∃ z, d • z = u
      constructor
      · rintro ⟨z, hz⟩
        refine ⟨z, hφ_inj d hd_pos ?_⟩
        have h1 : ofCoord basisO1 (coordO1Equiv.symm ⟨φ d u, hI_le hu⟩) =
            ofCoord basisO1 (TauTrack.GrossZagier.mulO1 z v) := by
          rw [← hz]; rfl
        have hmem := congrArg Subtype.val (coordO1Equiv.apply_symm_apply ⟨φ d u, hI_le hu⟩)
        change ofCoord basisO1 (coordO1Equiv.symm ⟨φ d u, hI_le hu⟩) = φ d u at hmem
        have hmul : ofCoord basisO1 (TauTrack.GrossZagier.mulO1 z v) = ofCoord basisO1 z * x₀ :=
          (TauTrack.GrossZagier.ofCoord_mul_O1 z v).symm
        have h1' : φ d u = ofCoord basisO1 z * x₀ := by rw [← hmem, h1, hmul]
        have h2 : φ d (d • z) = ofCoord basisO1 z * x₀ := by
          simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_nsmul]
          have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
          rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hd0, one_smul]
        exact h2.trans h1'.symm
      · rintro ⟨z, hz⟩
        refine ⟨z, ?_⟩
        apply ofCoord_O1_injective
        have hmem := congrArg Subtype.val (coordO1Equiv.apply_symm_apply ⟨φ d u, hI_le hu⟩)
        change ofCoord basisO1 (coordO1Equiv.symm ⟨φ d u, hI_le hu⟩) = φ d u at hmem
        rw [hmem, leftMulO1Hom_eq]
        have h2 : φ d (d • z) = ofCoord basisO1 z * x₀ := by
          simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_nsmul]
          have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
          rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hd0, one_smul]
        rw [← hz, h2, TauTrack.GrossZagier.ofCoord_mul_O1 z v]
    rw [← hker]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj).toEquiv
  have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
  rcases hd_cases with hd1 | hd2 | hd3 | hd4 | hd5 | hd6 | hd7 | hd8
  · left
    refine ⟨x₀, hx₀0, ?_⟩
    have htop : (leftMulO1Hom v).range.addSubgroupOf I_coord = ⊤ :=
      AddSubgroup.index_eq_one.mp hd1
    have hI_eq : (leftMulO1Hom v).range = I_coord := by
      refine le_antisymm hsub_le fun w hw ↦ ?_
      have : (⟨w, hw⟩ : I_coord) ∈ (⊤ : AddSubgroup I_coord) := trivial
      rw [← htop] at this; exact this
    ext y
    simp only [AddSubgroup.mem_map, Subring.mem_toAddSubgroup, AddMonoidHom.coe_mulRight]
    constructor
    · intro hyI
      obtain ⟨w, hw⟩ := hI_le hyI
      have hwI : w ∈ I_coord := (hI_coord_eq w).mpr (hw ▸ hyI)
      obtain ⟨u, hu⟩ := hI_eq ▸ hwI
      refine ⟨ofCoord basisO1 u, ⟨u, rfl⟩, ?_⟩
      rw [← leftMulO1Hom_eq, hu, hw]
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact hI_mul _ ⟨u, rfl⟩ _ hx₀I
  · exfalso
    have h2_le : (nsmulAddMonoidHom 2).range ≤ J_d := by
      rintro _ ⟨u, rfl⟩; rw [← hd2]; exact hJ_nsmul d hd_pos u
    have hJ_idx2 : ((nsmulAddMonoidHom 2).range.addSubgroupOf J_d).index = 2 := by
      conv_lhs => rw [← hd2]
      rw [hJ_idx, hd2]
    exact no_leftO1_index_two_2 J_d (hJ_mul d) h2_le hJ_idx2
  · exfalso
    have hJ_idx3 : ((nsmulAddMonoidHom 3).range.addSubgroupOf J_d).index = 3 := by
      conv_lhs => rw [← hd3]
      rw [hJ_idx, hd3]
    have hcard : Nat.card (J_d.map (modP 3)) = 3 := by
      rw [card_map_modP, ker_modP 3 (by norm_num)]; exact hJ_idx3
    exact o1Mod_card_ne_357 3 (by simp) (J_d.map (modP 3)) (map_modP_submodule 3 J_d (hJ_mul d)) hcard
  · have hd4' : (nsmulAddMonoidHom (α := Fin 4 → ℤ) 4) = nsmulAddMonoidHom d :=
      congrArg (nsmulAddMonoidHom (α := Fin 4 → ℤ)) hd4.symm
    have h4_le : (nsmulAddMonoidHom 4).range ≤ J_d := by
      rintro _ ⟨u, rfl⟩; rw [hd4']; exact hJ_nsmul d hd_pos u
    have hJ_idx4 : ((nsmulAddMonoidHom 4).range.addSubgroupOf J_d).index = 4 := by
      rw [hd4', hJ_idx, hd4]
    have hJ_le_ker : J_d ≤ (modP 2).ker :=
      leftO1_index_four_le_ker J_d (hJ_mul d) h4_le hJ_idx4
    let J₂ := I.comap (φ 2)
    have hJ₂_eq : J₂ = J_d.comap (nsmulAddMonoidHom 2) := by
      ext u
      simp only [J₂, J_d, AddSubgroup.mem_comap, nsmulAddMonoidHom_apply]
      have hφ_eq : φ d (2 • u) = φ 2 u := by
        have hd4q : (d : ℚ) = 4 := by exact_mod_cast hd4
        simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_nsmul,
          ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, hd4q]
        congr 1; norm_num
      rw [hφ_eq]
    have h2_le_J₂ : (nsmulAddMonoidHom 2).range ≤ J₂ := by
      rintro _ ⟨u, hu⟩; rw [← hu]; exact hJ_nsmul 2 (by norm_num) u
    have hJ₂_idx : ((nsmulAddMonoidHom 2).range.addSubgroupOf J₂).index = 4 := by
      rw [hJ₂_eq, index_comap_two]
      have hmul := relIndex_ker_inf_mul J_d 2 2 (by norm_num) h4_le
      have hbot : J_d.map (modP 2) = ⊥ := by
        ext x; simp only [AddSubgroup.mem_map, AddSubgroup.mem_bot]
        exact ⟨fun ⟨w, hw, hwx⟩ ↦ hwx ▸ hJ_le_ker hw, fun h0 ↦ ⟨0, J_d.zero_mem, h0 ▸ map_zero _⟩⟩
      rw [hbot, Nat.card_unique, mul_one] at hmul
      rw [hmul, show 2 * 2 = 4 from rfl, hJ_idx4]
    have hJ₂_map : J₂.map (φ 2) = I := by
      ext y
      simp only [AddSubgroup.mem_map, J₂, AddSubgroup.mem_comap]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hyI
        obtain ⟨w, hwJ, rfl⟩ := hJ_map ▸ hyI
        have hw_ker : w ∈ (nsmulAddMonoidHom 2).range := by
          rw [← ker_modP 2 (by norm_num)]; exact hJ_le_ker hwJ
        obtain ⟨u, rfl⟩ := hw_ker
        refine ⟨u, ?_, ?_⟩
        · change u ∈ J₂; rw [hJ₂_eq]; exact hwJ
        · have h2u : ofCoord basisO1 (2 • u) = (2 : ℚ) • ofCoord basisO1 u := by
            ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring
          simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, nsmulAddMonoidHom_apply]
          rw [h2u, smul_mul_assoc, smul_smul, hd4]
          norm_num
    let S₂' := J₂.map (modP 2)
    have hS₂'_card : Nat.card S₂' = 4 := by
      rw [card_map_modP, ker_modP 2 (by norm_num)]; exact hJ₂_idx
    have hJ₂_iff_mod2 : ∀ u : Fin 4 → ℤ, u ∈ J₂ ↔ modP 2 u ∈ S₂' := by
      intro u
      refine ⟨fun hu ↦ ⟨u, hu, rfl⟩, fun ⟨w, hw, hwu⟩ ↦ ?_⟩
      have hdiff : u - w ∈ (modP 2).ker := by simp [hwu]
      rw [ker_modP 2 (by norm_num)] at hdiff
      rw [show u = w + (u - w) from by abel]
      exact J₂.add_mem hw (h2_le_J₂ hdiff)
    rcases o1Mod2_card_four S₂' (map_modP_submodule 2 J₂ (hJ_mul 2)) hS₂'_card with hL0 | hL1 | hL2
    · left
      let g₀ : B11 := ofCoord basisO1 ![1, 1, 0, 0]
      let x₁ : B11 := (2 : ℚ)⁻¹ • (g₀ * x₀)
      have hg₀0 : g₀ ≠ 0 := fun h0 ↦ by
        have := congrArg QuaternionAlgebra.re h0
        simp [g₀, TauTrack.GrossZagier.ofCoord_O1] at this
      have hx₁0 : x₁ ≠ 0 := by
        intro h0
        have h1 : g₀ * x₀ = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
        have h2 : nrd (g₀ * x₀) = 0 := by rw [h1]; simp [nrd]
        rw [nrd_mul_B11] at h2
        rcases mul_eq_zero.mp h2 with h | h
        · exact (nrd_pos_B11 hg₀0).ne' h
        · exact (nrd_pos_B11 hx₀0).ne' h
      refine ⟨x₁, hx₁0, ?_⟩
      ext y
      simp only [AddSubgroup.mem_map, Subring.mem_toAddSubgroup, AddMonoidHom.coe_mulRight]
      constructor
      · intro hyI
        rw [← hJ₂_map] at hyI
        obtain ⟨u, hu, rfl⟩ := hyI
        have hu' : modP 2 u ∈ L0_mod2 := (hL0 _).mp ((hJ₂_iff_mod2 u).mp hu)
        obtain ⟨r, hrO1, hrg⟩ := (mem_O1_mul_g0_iff_mod2 u).mpr hu'
        exact ⟨r, hrO1, by
          simp [x₁, g₀, φ, ← hrg, Algebra.mul_smul_comm, mul_assoc]⟩
      · rintro ⟨r, hrO1, rfl⟩
        rw [← hJ₂_map]
        obtain ⟨u, hu⟩ := O1.mul_mem hrO1 ⟨![1, 1, 0, 0], rfl⟩
        refine ⟨u, (hJ₂_iff_mod2 u).mpr ((hL0 _).mpr ((mem_O1_mul_g0_iff_mod2 u).mp ⟨r, hrO1, hu.symm⟩)), ?_⟩
        simp only [x₁, g₀, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [hu, mul_assoc, Algebra.mul_smul_comm]
        norm_num
    · right
      let x₁ : B11 := (2 : ℚ)⁻¹ • x₀
      have hx₁0 : x₁ ≠ 0 := fun h0 ↦ hx₀0 ((smul_eq_zero.mp h0).resolve_left (by norm_num))
      refine ⟨x₁, hx₁0, ?_⟩
      ext y
      simp only [AddSubgroup.mem_map, AddMonoidHom.coe_mulRight]
      constructor
      · intro hyI
        rw [← hJ₂_map] at hyI
        obtain ⟨u, hu, rfl⟩ := hyI
        have hu' : modP 2 u ∈ L1_mod2 := (hL1 _).mp ((hJ₂_iff_mod2 u).mp hu)
        exact ⟨ofCoord basisO1 u, (mem_I12_11_iff_mod2 u).mpr hu', by
          simp [x₁, φ, Algebra.mul_smul_comm]⟩
      · rintro ⟨b, hbI, rfl⟩
        rw [← hJ₂_map]
        obtain ⟨u, hu⟩ := I12_11_le_O1 hbI
        exact ⟨u, (hJ₂_iff_mod2 u).mpr ((hL1 _).mpr ((mem_I12_11_iff_mod2 u).mp (hu ▸ hbI))), by
          simp [x₁, φ, hu, Algebra.mul_smul_comm]⟩
    · right
      let i_q : B11 := ofCoord basisO1 ![0, 1, 0, 0]
      let x₁ : B11 := (2 : ℚ)⁻¹ • (i_q * x₀)
      have hiq0 : i_q ≠ 0 := fun h0 ↦ by
        have := congrArg QuaternionAlgebra.imI h0
        simp [i_q, TauTrack.GrossZagier.ofCoord_O1] at this
      have hx₁0 : x₁ ≠ 0 := by
        intro h0
        have h1 : i_q * x₀ = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
        have h2 : nrd (i_q * x₀) = 0 := by rw [h1]; simp [nrd]
        rw [nrd_mul_B11] at h2
        rcases mul_eq_zero.mp h2 with h | h
        · exact (nrd_pos_B11 hiq0).ne' h
        · exact (nrd_pos_B11 hx₀0).ne' h
      refine ⟨x₁, hx₁0, ?_⟩
      ext y
      simp only [AddSubgroup.mem_map, AddMonoidHom.coe_mulRight]
      constructor
      · intro hyI
        rw [← hJ₂_map] at hyI
        obtain ⟨u, hu, rfl⟩ := hyI
        have hu' : modP 2 u ∈ L2_mod2 := (hL2 _).mp ((hJ₂_iff_mod2 u).mp hu)
        obtain ⟨b, hbI, hbi⟩ := (mem_I12_11_mul_i_iff_mod2 u).mpr hu'
        exact ⟨b, hbI, by
          simp [x₁, i_q, φ, ← hbi, Algebra.mul_smul_comm, mul_assoc]⟩
      · rintro ⟨b, hbI, rfl⟩
        rw [← hJ₂_map]
        obtain ⟨u, hu⟩ := O1.mul_mem (I12_11_le_O1 hbI) ⟨![0, 1, 0, 0], rfl⟩
        exact ⟨u, (hJ₂_iff_mod2 u).mpr ((hL2 _).mpr ((mem_I12_11_mul_i_iff_mod2 u).mp ⟨b, hbI, hu.symm⟩)), by
          simp [x₁, i_q, φ, hu, Algebra.mul_smul_comm, mul_assoc]⟩
  · exfalso
    have hJ_idx5 : ((nsmulAddMonoidHom 5).range.addSubgroupOf J_d).index = 5 := by
      conv_lhs => rw [← hd5]
      rw [hJ_idx, hd5]
    have hcard : Nat.card (J_d.map (modP 5)) = 5 := by
      rw [card_map_modP, ker_modP 5 (by norm_num)]; exact hJ_idx5
    exact o1Mod_card_ne_357 5 (by simp) (J_d.map (modP 5)) (map_modP_submodule 5 J_d (hJ_mul d)) hcard
  · exfalso
    have h6_le : (nsmulAddMonoidHom 6).range ≤ J_d := by
      rintro _ ⟨u, rfl⟩; rw [← hd6]; exact hJ_nsmul d hd_pos u
    have hJ_idx6 : ((nsmulAddMonoidHom 6).range.addSubgroupOf J_d).index = 6 := by
      conv_lhs => rw [← hd6]
      rw [hJ_idx, hd6]
    exact no_leftO1_index_six J_d (hJ_mul d) h6_le hJ_idx6
  · exfalso
    have hJ_idx7 : ((nsmulAddMonoidHom 7).range.addSubgroupOf J_d).index = 7 := by
      conv_lhs => rw [← hd7]
      rw [hJ_idx, hd7]
    have hcard : Nat.card (J_d.map (modP 7)) = 7 := by
      rw [card_map_modP, ker_modP 7 (by norm_num)]; exact hJ_idx7
    exact o1Mod_card_ne_357 7 (by simp) (J_d.map (modP 7)) (map_modP_submodule 7 J_d (hJ_mul d)) hcard
  · exfalso
    have h8_le : (nsmulAddMonoidHom 8).range ≤ J_d := by
      rintro _ ⟨u, rfl⟩; rw [← hd8]; exact hJ_nsmul d hd_pos u
    have hJ_idx8 : ((nsmulAddMonoidHom 8).range.addSubgroupOf J_d).index = 8 := by
      conv_lhs => rw [← hd8]
      rw [hJ_idx, hd8]
    exact no_leftO1_index_eight J_d (hJ_mul d) h8_le hJ_idx8

end IdealClass11

section OptimalEmbeddings11

open Quaternion NumberField
open TauTrack.GrossZagier.GrossGenus

/-- If `D < 0` then `(D : ℚ)` is not a square. -/
private lemma not_isSquare_rat_of_neg {D : ℤ} (hD : D < 0) : ¬ IsSquare (D : ℚ) := by
  rintro ⟨r, hr⟩
  have h1 : (0 : ℚ) ≤ r * r := mul_self_nonneg r
  have h2 : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD
  linarith

/-- The generator `ω_D = (D + √D) / 2` of `𝓞 (QuadraticAlgebra ℚ D 0)`. -/
private def omegaD (D : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0 :=
  ⟨(D : ℚ) / 2, 1 / 2⟩

private lemma omegaD_sq (D : ℤ) :
    omegaD D * omegaD D - (D : ℚ) • omegaD D +
      (⟨((D ^ 2 - D : ℤ) : ℚ) / 4, 0⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = 0 := by
  ext <;> simp [omegaD] <;> ring

private lemma omegaD_isIntegral {D : ℤ} (hD : Int.IsFundamentalDiscr D) :
    IsIntegral ℤ (omegaD D) := by
  have hdvd : (4 : ℤ) ∣ D ^ 2 - D := by
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨h1, _⟩ | ⟨h0, _⟩
    · have : D = 4 * (D / 4) + 1 := by omega
      rw [this]; exact ⟨4 * (D / 4) ^ 2 + D / 4, by ring⟩
    · have : D = 4 * (D / 4) := by omega
      rw [this]; exact ⟨4 * (D / 4) ^ 2 - D / 4, by ring⟩
  let c : ℤ := (D ^ 2 - D) / 4
  have hc : (4 : ℤ) * c = D ^ 2 - D := Int.mul_ediv_cancel' hdvd
  refine ⟨Polynomial.X ^ 2 - (Polynomial.C D * Polynomial.X - Polynomial.C c), ?_, ?_⟩
  · have hdeg : (Polynomial.C D * Polynomial.X - Polynomial.C c).degree ≤ 1 := by
      compute_degree!
    exact Polynomial.monic_X_pow_sub (lt_of_le_of_lt hdeg (by decide))
  · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_mul, Polynomial.eval₂_C]
    have hc' : (c : ℚ) = ((D ^ 2 - D : ℤ) : ℚ) / 4 := by
      have : (4 : ℚ) * (c : ℚ) = ((D ^ 2 - D : ℤ) : ℚ) := by exact_mod_cast hc
      linarith
    ext <;> simp [sq, omegaD, hc'] <;> ring

private lemma mem_O_K_iff_exists_int {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (α : QuadraticAlgebra ℚ (D : ℚ) 0) :
    IsIntegral ℤ α ↔
      ∃ m n : ℤ, α = (m : QuadraticAlgebra ℚ (D : ℚ) 0) +
        (n : QuadraticAlgebra ℚ (D : ℚ) 0) * omegaD D := by
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hD_neg⟩
  have hstar_int : ∀ (c : ℤ),
      star ((Int.castRingHom (QuadraticAlgebra ℚ (D : ℚ) 0)) c) =
        (Int.castRingHom (QuadraticAlgebra ℚ (D : ℚ) 0)) c := fun c ↦ by
    ext <;> simp
  have hbar_int : IsIntegral ℤ α → IsIntegral ℤ (star α) := by
    rintro ⟨p, hp, hpa⟩
    refine ⟨p, hp, ?_⟩
    have hst' : ∀ q : Polynomial ℤ,
        q.eval₂ (Int.castRingHom (QuadraticAlgebra ℚ (D : ℚ) 0)) (star α) =
          star (q.eval₂ (Int.castRingHom (QuadraticAlgebra ℚ (D : ℚ) 0)) α) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ => simp only [Polynomial.eval₂_add, star_add, hq₁, hq₂]
      | monomial n c =>
        simp only [Polynomial.eval₂_monomial, star_mul, star_pow, hstar_int, mul_comm]
    have hst := hst' p
    change p.eval₂ (Int.castRingHom (QuadraticAlgebra ℚ (D : ℚ) 0)) (star α) = 0
    rw [hst, show p.eval₂ (Int.castRingHom (QuadraticAlgebra ℚ (D : ℚ) 0)) α = 0 from hpa,
      star_zero]
  have hq_int_of_alg : ∀ q : ℚ,
      IsIntegral ℤ (algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) q) → ∃ z : ℤ, q = z := by
    intro q ⟨p, hp, hpa⟩
    have hq : IsIntegral ℤ q := by
      refine ⟨p, hp, ?_⟩
      apply FaithfulSMul.algebraMap_injective ℚ (QuadraticAlgebra ℚ (D : ℚ) 0)
      have hhom := Polynomial.hom_eval₂ p (Int.castRingHom ℚ)
        (algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0)) q
      rw [map_zero]
      have heq : (algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0)).comp (Int.castRingHom ℚ) =
          Int.castRingHom (QuadraticAlgebra ℚ (D : ℚ) 0) := by
        ext1; simp
      rw [heq] at hhom
      exact hhom.trans hpa
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
    exact ⟨z, hz.symm⟩
  constructor
  · intro hα
    have hbar := hbar_int hα
    have h_alg : ∀ q : ℚ, algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) q = ⟨q, 0⟩ := fun _ ↦ rfl
    have hsum : α + star α = algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) (2 * α.re) := by
      have hst : star α = (⟨α.re, -α.im⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) := by ext <;> simp
      rw [hst, h_alg]; ext <;> simp; ring
    have hprod : α * star α =
        algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) (α.re ^ 2 - (D : ℚ) * α.im ^ 2) := by
      have hst : star α = (⟨α.re, -α.im⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) := by ext <;> simp
      rw [hst, h_alg]; ext <;> simp <;> ring
    obtain ⟨t, ht⟩ := hq_int_of_alg (2 * α.re) (hsum ▸ hα.add hbar)
    obtain ⟨N, hN⟩ := hq_int_of_alg (α.re ^ 2 - (D : ℚ) * α.im ^ 2) (hprod ▸ hα.mul hbar)
    have heq : (D : ℚ) * (2 * α.im) ^ 2 = ((t ^ 2 - 4 * N : ℤ) : ℚ) := by
      push_cast; rw [← ht, ← hN]; ring
    have hrat_sq_int : ∀ (c : ℤ) (hc : Squarefree c) (q : ℚ),
        (c : ℚ) * q ^ 2 ∈ Set.range (Int.cast : ℤ → ℚ) → ∃ u : ℤ, q = u := by
      intro c hc q ⟨z, hz⟩
      have hc0 : c ≠ 0 := hc.ne_zero
      have h1 : IsIntegral ℤ ((c : ℚ) * q) := by
        refine ⟨Polynomial.X ^ 2 - Polynomial.C (c * z), ?_, ?_⟩
        · exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
        · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
          push_cast
          linear_combination (c : ℚ) * hz.symm
      obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
      have hcq : (c : ℚ) * q = k := hk.symm
      have hkz : k ^ 2 = c * z := by
        exact_mod_cast (by
          push_cast
          linear_combination -((c : ℚ) * hz) + (k + (c : ℚ) * q) * hcq.symm :
            ((k ^ 2 : ℤ) : ℚ) = ((c * z : ℤ) : ℚ))
      have hdiv : c ∣ k := by
        by_cases hk0 : k = 0
        · subst hk0; exact dvd_zero c
        · have hnat : c.natAbs ∣ k.natAbs ^ 2 := by
            have hd : c ∣ k ^ 2 := ⟨z, hkz⟩
            simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hd
          have hsf : Squarefree c.natAbs := Int.squarefree_natAbs.mpr hc
          have hk0' : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk0
          have hnat' : c.natAbs ∣ k.natAbs := by
            rw [← Nat.factorization_le_iff_dvd hsf.ne_zero hk0']
            intro p
            by_cases hp : p.Prime
            · have hle1 : c.natAbs.factorization p ≤ 1 := by
                by_contra hgt
                have h2 : p ^ 2 ∣ c.natAbs := (hp.pow_dvd_iff_le_factorization hsf.ne_zero).mpr (by omega)
                exact hp.ne_one (Nat.isUnit_iff.mp (hsf p (by simpa [sq] using h2)))
              have hle2 : c.natAbs.factorization p ≤ 2 * k.natAbs.factorization p := by
                have hle := (Nat.factorization_le_iff_dvd hsf.ne_zero (pow_ne_zero 2 hk0')).mpr hnat p
                simpa [Nat.factorization_pow] using hle
              omega
            · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
          exact Int.natAbs_dvd_natAbs.mp hnat'
      obtain ⟨u, hu⟩ := hdiv
      refine ⟨u, ?_⟩
      have : (c : ℚ) * q = (c : ℚ) * (u : ℚ) := by rw [hcq, hu]; push_cast; ring
      exact mul_left_cancel₀ (Int.cast_ne_zero.mpr hc0) this
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨hmod, hsf⟩ | ⟨hmod, hsf, h4⟩
    · obtain ⟨u, hu⟩ := hrat_sq_int D hsf (2 * α.im) ⟨t ^ 2 - 4 * N, heq.symm⟩
      have hsq : t ^ 2 - D * u ^ 2 = 4 * N := by
        have : ((t ^ 2 - D * u ^ 2 : ℤ) : ℚ) = ((4 * N : ℤ) : ℚ) := by
          push_cast at heq ⊢; rw [← hu]; linarith [heq]
        exact_mod_cast this
      have hpar : (2 : ℤ) ∣ t - D * u := by
        have hD1 : D - 1 = 4 * ((D - 1) / 4) := by omega
        have hsub : (t - D * u) * (t + D * u) = (t ^ 2 - D * u ^ 2) - D * (D - 1) * u ^ 2 := by ring
        rw [hsq, hD1] at hsub
        have h4d : (4 : ℤ) ∣ (t - D * u) * (t + D * u) :=
          ⟨N - D * ((D - 1) / 4) * u ^ 2, by linear_combination hsub⟩
        have hsum_par : t + D * u = (t - D * u) + 2 * (D * u) := by ring
        rw [hsum_par] at h4d
        by_contra hodd
        have h1 : t - D * u = 2 * ((t - D * u) / 2) + 1 := by omega
        obtain ⟨q, hq⟩ := h4d
        rw [h1] at hq
        have hmod2 : ((2 * ((t - D * u) / 2) + 1) * (2 * ((t - D * u) / 2) + 1 + 2 * (D * u))) % 2 = (4 * q) % 2 :=
          congrArg (· % 2) hq
        have h4q : (4 * q) % 2 = 0 := by omega
        rw [Int.mul_emod, Int.add_emod, Int.add_emod _ (2 * (D * u)),
          Int.mul_emod_right, Int.mul_emod_right, h4q] at hmod2
        norm_num at hmod2
      obtain ⟨m, hm⟩ := hpar
      refine ⟨m, u, ?_⟩
      ext <;> simp [omegaD]
      · have hm' : (t : ℚ) - (D : ℚ) * (u : ℚ) = 2 * (m : ℚ) := by exact_mod_cast hm
        linarith
      · linarith
    · have hD4 : D = 4 * (D / 4) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod)).symm
      have heq' : ((D / 4 : ℤ) : ℚ) * (4 * α.im) ^ 2 = ((t ^ 2 - 4 * N : ℤ) : ℚ) := by
        have hDq : (D : ℚ) = 4 * ((D / 4 : ℤ) : ℚ) := by exact_mod_cast hD4
        calc ((D / 4 : ℤ) : ℚ) * (4 * α.im) ^ 2
            = (4 * ((D / 4 : ℤ) : ℚ)) * (2 * α.im) ^ 2 := by ring
          _ = (D : ℚ) * (2 * α.im) ^ 2 := by rw [← hDq]
          _ = ((t ^ 2 - 4 * N : ℤ) : ℚ) := heq
      obtain ⟨v, hv⟩ := hrat_sq_int (D / 4) hsf (4 * α.im) ⟨t ^ 2 - 4 * N, heq'.symm⟩
      have hsq : (D / 4) * v ^ 2 = t ^ 2 - 4 * N := by
        have : (((D / 4) * v ^ 2 : ℤ) : ℚ) = ((t ^ 2 - 4 * N : ℤ) : ℚ) := by
          push_cast at heq' ⊢; rw [← hv]; exact heq'
        exact_mod_cast this
      have hv_even : (2 : ℤ) ∣ v := by
        have hmod4 : ((D / 4) * v ^ 2) % 4 = (t ^ 2 - 4 * N) % 4 := congrArg (· % 4) hsq
        rw [sq, sq, Int.mul_emod, Int.mul_emod v v, Int.sub_emod, Int.mul_emod t t,
          show (4 * N) % 4 = 0 from by omega, sub_zero, Int.emod_emod] at hmod4
        have hv4 : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
        have ht4 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
        rcases h4 with h4m | h4m <;> rcases hv4 with hv0 | hv1 | hv2 | hv3 <;>
          rcases ht4 with ht0 | ht1 | ht2 | ht3
        all_goals (rw [h4m] at hmod4)
        all_goals (try rw [hv0] at hmod4)
        all_goals (try rw [hv1] at hmod4)
        all_goals (try rw [hv2] at hmod4)
        all_goals (try rw [hv3] at hmod4)
        all_goals (try rw [ht0] at hmod4)
        all_goals (try rw [ht1] at hmod4)
        all_goals (try rw [ht2] at hmod4)
        all_goals (try rw [ht3] at hmod4)
        all_goals omega
      obtain ⟨b, hb⟩ := hv_even
      have ht_even : (2 : ℤ) ∣ t := by
        have hsq' : 4 * ((D / 4) * b ^ 2 + N) = t ^ 2 := by
          rw [hb] at hsq; linarith [hsq]
        have hmod4 : (4 * ((D / 4) * b ^ 2 + N)) % 4 = t ^ 2 % 4 := congrArg (· % 4) hsq'
        rw [Int.mul_emod_right, sq, Int.mul_emod t t] at hmod4
        have ht4 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
        rcases ht4 with ht0 | ht1 | ht2 | ht3
        · rw [ht0] at hmod4; omega
        · rw [ht1] at hmod4; omega
        · rw [ht2] at hmod4; omega
        · rw [ht3] at hmod4; omega
      obtain ⟨k, hk⟩ := ht_even
      refine ⟨k - (D / 2) * b, b, ?_⟩
      have hD2 : (D : ℚ) / 2 = ((D / 2 : ℤ) : ℚ) := by
        have : (D : ℚ) = 2 * ((D / 2 : ℤ) : ℚ) := by exact_mod_cast (by omega : D = 2 * (D / 2))
        linarith
      have hm_eq : ((k - (D / 2) * b : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) =
          ⟨((k - (D / 2) * b : ℤ) : ℚ), 0⟩ :=
        (map_intCast (algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0)) _).symm
      have hb_eq : ((b : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) = ⟨(b : ℚ), 0⟩ :=
        (map_intCast (algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0)) _).symm
      rw [hm_eq, hb_eq]
      ext <;> simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, omegaD, zero_mul, add_zero,
        mul_zero]
      · have hk' : (t : ℚ) = 2 * (k : ℚ) := by exact_mod_cast hk
        have hD2' : ((D / 2 : ℤ) : ℚ) = (D : ℚ) / 2 := hD2.symm
        push_cast; rw [hD2']; linarith
      · have hb' : 4 * α.im = 2 * (b : ℚ) := by
          have : (v : ℚ) = 2 * (b : ℚ) := by exact_mod_cast hb
          linarith
        linarith
  · rintro ⟨m, n, rfl⟩
    exact (isIntegral_intCast (R := ℤ) m).add
      ((isIntegral_intCast (R := ℤ) n).mul (omegaD_isIntegral hD_fund))

private lemma card_units_O1 : Nat.card O1ˣ = 4 := by
  have hstar_O1 : ∀ x : Fin 4 → ℤ, ofCoord basisO1 ![x 0 + x 2, -x 1, -x 2, -x 3] = star (ofCoord basisO1 x) := by
    intro x; ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring
  let S : Finset (Fin 4 → ℤ) := {![1, 0, 0, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, -1, 0, 0]}
  have hS_card : S.card = 4 := by decide
  have hunit_iff : ∀ x : Fin 4 → ℤ, IsUnit (⟨ofCoord basisO1 x, ⟨x, rfl⟩⟩ : O1) ↔ x ∈ S := by
    intro x
    constructor
    · intro ⟨u, hu⟩
      have hu1 : ((u : O1) : B11) * ((u⁻¹ : O1ˣ) : B11) = 1 := congrArg Subtype.val u.val_inv
      obtain ⟨y, hy⟩ := (u⁻¹ : O1ˣ).1.2
      have hmul : nrd (ofCoord basisO1 x) * nrd (ofCoord basisO1 y) = 1 := by
        have h1 : nrd (((u : O1) : B11) * ((u⁻¹ : O1ˣ) : B11)) = 1 := by rw [hu1]; simp [nrd]
        rw [nrd_mul_B11, congrArg Subtype.val hu, ← hy] at h1
        exact h1
      have h2x : ∃ a : ℤ, 2 * nrd (ofCoord basisO1 x) = 2 * a := by
        refine ⟨x 0 ^ 2 + x 0 * x 2 + x 1 ^ 2 + x 1 * x 3 + 3 * x 2 ^ 2 + 3 * x 3 ^ 2, ?_⟩
        simp [nrd, TauTrack.GrossZagier.ofCoord_O1]; ring
      have h2y : ∃ b : ℤ, 2 * nrd (ofCoord basisO1 y) = 2 * b := by
        refine ⟨y 0 ^ 2 + y 0 * y 2 + y 1 ^ 2 + y 1 * y 3 + 3 * y 2 ^ 2 + 3 * y 3 ^ 2, ?_⟩
        simp [nrd, TauTrack.GrossZagier.ofCoord_O1]; ring
      obtain ⟨a, ha⟩ := h2x
      obtain ⟨b, hb⟩ := h2y
      have hab : a * b = 1 := by
        have hx1 : nrd (ofCoord basisO1 x) = a := by linarith
        have hy1 : nrd (ofCoord basisO1 y) = b := by linarith
        exact_mod_cast (by push_cast; rw [← hx1, ← hy1, hmul] : ((a * b : ℤ) : ℚ) = 1)
      have ha_pos : 0 ≤ a := by
        have h0 : 0 ≤ nrd (ofCoord basisO1 x) := by
          simp [nrd, TauTrack.GrossZagier.ofCoord_O1]; positivity
        exact_mod_cast (by linarith [h0, ha] : (0 : ℚ) ≤ a)
      have ha1 : a = 1 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one hab with h | h <;> linarith
      have hq : 4 * a = (2 * x 0 + x 2) ^ 2 + (2 * x 1 + x 3) ^ 2 + 11 * x 2 ^ 2 + 11 * x 3 ^ 2 := by
        have hq' : 4 * nrd (ofCoord basisO1 x) = ((2 * x 0 + x 2 : ℤ) : ℚ) ^ 2 + ((2 * x 1 + x 3 : ℤ) : ℚ) ^ 2 +
            11 * (x 2 : ℚ) ^ 2 + 11 * (x 3 : ℚ) ^ 2 := by
          simp [nrd, TauTrack.GrossZagier.ofCoord_O1]; ring
        have hq'' : ((4 * a : ℤ) : ℚ) =
            (((2 * x 0 + x 2) ^ 2 + (2 * x 1 + x 3) ^ 2 + 11 * x 2 ^ 2 + 11 * x 3 ^ 2 : ℤ) : ℚ) := by
          push_cast at hq' ⊢; linarith [hq', ha]
        exact_mod_cast hq''
      rw [ha1] at hq
      have hx2 : x 2 = 0 := by nlinarith [sq_nonneg (2 * x 0 + x 2), sq_nonneg (2 * x 1 + x 3), sq_nonneg (x 3)]
      have hx3 : x 3 = 0 := by nlinarith [sq_nonneg (2 * x 0 + x 2), sq_nonneg (2 * x 1 + x 3), sq_nonneg (x 2)]
      rw [hx2, hx3] at hq
      have hx_eq : x = ![x 0, x 1, 0, 0] := by ext i; fin_cases i <;> simp [hx2, hx3]
      rw [hx_eq]
      have hx0 : -1 ≤ x 0 ∧ x 0 ≤ 1 := by constructor <;> nlinarith [sq_nonneg (x 1)]
      have hx1 : -1 ≤ x 1 ∧ x 1 ≤ 1 := by constructor <;> nlinarith [sq_nonneg (x 0)]
      rcases hx0 with ⟨h0a, h0b⟩; rcases hx1 with ⟨h1a, h1b⟩
      interval_cases h0 : x 0 <;> interval_cases h1 : x 1 <;>
        (try (exfalso; omega)) <;> simp [S]
    · intro hx
      have h1 : nrd (ofCoord basisO1 x) = 1 := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> simp [nrd, TauTrack.GrossZagier.ofCoord_O1]
      refine ⟨⟨⟨ofCoord basisO1 x, ⟨x, rfl⟩⟩,
          ⟨ofCoord basisO1 ![x 0 + x 2, -x 1, -x 2, -x 3], ⟨_, rfl⟩⟩, ?_, ?_⟩, rfl⟩
      · ext1; change ofCoord basisO1 x * ofCoord basisO1 ![x 0 + x 2, -x 1, -x 2, -x 3] = 1
        rw [hstar_O1, mul_star_eq_nrd, h1]; rfl
      · ext1; change ofCoord basisO1 ![x 0 + x 2, -x 1, -x 2, -x 3] * ofCoord basisO1 x = 1
        rw [hstar_O1]
        have h' : star (ofCoord basisO1 x) * ofCoord basisO1 x = ((nrd (ofCoord basisO1 x) : ℚ) : B11) := by
          ext <;> simp <;> (try unfold nrd) <;> ring
        rw [h', h1]; rfl
  let e : O1ˣ ≃ S :=
    { toFun := fun u ↦ ⟨coordO1Equiv.symm u.1, (hunit_iff (coordO1Equiv.symm u.1)).mp (by
        have h : (⟨ofCoord basisO1 (coordO1Equiv.symm u.1), ⟨_, rfl⟩⟩ : O1) = u.1 :=
          coordO1Equiv.apply_symm_apply u.1
        rw [h]; exact u.isUnit)⟩
      invFun := fun ⟨x, hx⟩ ↦ ((hunit_iff x).mpr hx).unit
      left_inv := fun u ↦ by
        apply Units.ext
        exact coordO1Equiv.apply_symm_apply u.1
      right_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        exact ofCoord_O1_injective (congrArg Subtype.val
          (coordO1Equiv.apply_symm_apply ⟨ofCoord basisO1 x, ⟨x, rfl⟩⟩)) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hS_card]

private lemma card_units_O2 : Nat.card O2ˣ = 6 := by
  have hstar_O2 : ∀ x : Fin 4 → ℤ, ofCoord basisO2 ![x 0 - x 1 - x 2, -x 1, -x 2, -x 3] = star (ofCoord basisO2 x) := by
    intro x; ext <;> simp [TauTrack.GrossZagier.ofCoord_O2] <;> ring
  have hO2_inj : Function.Injective (ofCoord basisO2) := by
    intro x y hxy
    have h0 := congrArg QuaternionAlgebra.re hxy
    have h1 := congrArg QuaternionAlgebra.imI hxy
    have h2 := congrArg QuaternionAlgebra.imJ hxy
    have h3 := congrArg QuaternionAlgebra.imK hxy
    simp only [TauTrack.GrossZagier.ofCoord_O2] at h0 h1 h2 h3
    ext i; fin_cases i
    · have : (x 0 : ℚ) = y 0 := by linarith
      exact_mod_cast this
    · have : (x 1 : ℚ) = y 1 := by linarith
      exact_mod_cast this
    · have : (x 2 : ℚ) = y 2 := by linarith
      exact_mod_cast this
    · have : (x 3 : ℚ) = y 3 := by linarith
      exact_mod_cast this
  let S : Finset (Fin 4 → ℤ) :=
    {![1, 0, 0, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, -1, 0, 0], ![1, 1, 0, 0], ![-1, -1, 0, 0]}
  have hS_card : S.card = 6 := by decide
  have hunit_iff : ∀ x : Fin 4 → ℤ, IsUnit (⟨ofCoord basisO2 x, ⟨x, rfl⟩⟩ : O2) ↔ x ∈ S := by
    intro x
    constructor
    · intro ⟨u, hu⟩
      have hu1 : ((u : O2) : B11) * ((u⁻¹ : O2ˣ) : B11) = 1 := congrArg Subtype.val u.val_inv
      obtain ⟨y, hy⟩ := (u⁻¹ : O2ˣ).1.2
      have hmul : nrd (ofCoord basisO2 x) * nrd (ofCoord basisO2 y) = 1 := by
        have h1 : nrd (((u : O2) : B11) * ((u⁻¹ : O2ˣ) : B11)) = 1 := by rw [hu1]; simp [nrd]
        rw [nrd_mul_B11, congrArg Subtype.val hu, ← hy] at h1
        exact h1
      have h2x : ∃ a : ℤ, 2 * nrd (ofCoord basisO2 x) = 2 * a := by
        refine ⟨x 0 ^ 2 - x 0 * x 1 - x 0 * x 2 + x 1 ^ 2 + x 1 * x 2 + x 1 * x 3 +
            4 * x 2 ^ 2 + 4 * x 2 * x 3 + 4 * x 3 ^ 2, ?_⟩
        simp [nrd, TauTrack.GrossZagier.ofCoord_O2]; ring
      have h2y : ∃ b : ℤ, 2 * nrd (ofCoord basisO2 y) = 2 * b := by
        refine ⟨y 0 ^ 2 - y 0 * y 1 - y 0 * y 2 + y 1 ^ 2 + y 1 * y 2 + y 1 * y 3 +
            4 * y 2 ^ 2 + 4 * y 2 * y 3 + 4 * y 3 ^ 2, ?_⟩
        simp [nrd, TauTrack.GrossZagier.ofCoord_O2]; ring
      obtain ⟨a, ha⟩ := h2x
      obtain ⟨b, hb⟩ := h2y
      have hab : a * b = 1 := by
        have hx1 : nrd (ofCoord basisO2 x) = a := by linarith
        have hy1 : nrd (ofCoord basisO2 y) = b := by linarith
        exact_mod_cast (by push_cast; rw [← hx1, ← hy1, hmul] : ((a * b : ℤ) : ℚ) = 1)
      have ha_pos : 0 ≤ a := by
        have h0 : 0 ≤ nrd (ofCoord basisO2 x) := by
          simp [nrd, TauTrack.GrossZagier.ofCoord_O2]; positivity
        exact_mod_cast (by linarith [h0, ha] : (0 : ℚ) ≤ a)
      have ha1 : a = 1 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one hab with h | h <;> linarith
      have hq : 16 * a = (4 * x 0 - 2 * x 1 - 2 * x 2) ^ 2 + (x 1 + 4 * x 2 - 3 * x 3) ^ 2 +
          11 * (2 * x 2 + 2 * x 3) ^ 2 + 11 * (x 1 + x 3) ^ 2 := by
        have hq' : 16 * nrd (ofCoord basisO2 x) = ((4 * x 0 - 2 * x 1 - 2 * x 2 : ℤ) : ℚ) ^ 2 +
            ((x 1 + 4 * x 2 - 3 * x 3 : ℤ) : ℚ) ^ 2 +
            11 * ((2 * x 2 + 2 * x 3 : ℤ) : ℚ) ^ 2 + 11 * ((x 1 + x 3 : ℤ) : ℚ) ^ 2 := by
          simp [nrd, TauTrack.GrossZagier.ofCoord_O2]; ring
        have hq'' : ((16 * a : ℤ) : ℚ) =
            (((4 * x 0 - 2 * x 1 - 2 * x 2) ^ 2 + (x 1 + 4 * x 2 - 3 * x 3) ^ 2 +
              11 * (2 * x 2 + 2 * x 3) ^ 2 + 11 * (x 1 + x 3) ^ 2 : ℤ) : ℚ) := by
          push_cast at hq' ⊢; linarith [hq', ha]
        exact_mod_cast hq''
      rw [ha1] at hq
      have hx23 : x 2 + x 3 = 0 := by
        have hsq1 : (2 * x 2 + 2 * x 3) ^ 2 ≤ 1 := by
          nlinarith [sq_nonneg (4 * x 0 - 2 * x 1 - 2 * x 2), sq_nonneg (x 1 + 4 * x 2 - 3 * x 3),
            sq_nonneg (x 1 + x 3)]
        nlinarith
      have hx13 : -1 ≤ x 1 + x 3 ∧ x 1 + x 3 ≤ 1 := by
        have hsq2 : (x 1 + x 3) ^ 2 ≤ 1 := by
          nlinarith [sq_nonneg (4 * x 0 - 2 * x 1 - 2 * x 2), sq_nonneg (x 1 + 4 * x 2 - 3 * x 3),
            sq_nonneg (2 * x 2 + 2 * x 3)]
        constructor <;> nlinarith
      have hx142 : -4 ≤ x 1 + 4 * x 2 - 3 * x 3 ∧ x 1 + 4 * x 2 - 3 * x 3 ≤ 4 := by
        have hsq3 : (x 1 + 4 * x 2 - 3 * x 3) ^ 2 ≤ 16 := by
          nlinarith [sq_nonneg (4 * x 0 - 2 * x 1 - 2 * x 2), sq_nonneg (2 * x 2 + 2 * x 3),
            sq_nonneg (x 1 + x 3)]
        constructor <;> nlinarith
      have hx2 : x 2 = 0 := by omega
      have hx3 : x 3 = 0 := by omega
      rw [hx2, hx3] at hq
      have hx_eq : x = ![x 0, x 1, 0, 0] := by ext i; fin_cases i <;> simp [hx2, hx3]
      rw [hx_eq]
      have hx1 : -1 ≤ x 1 ∧ x 1 ≤ 1 := by constructor <;> nlinarith [sq_nonneg (4 * x 0 - 2 * x 1)]
      have hx0 : -1 ≤ x 0 ∧ x 0 ≤ 1 := by constructor <;> nlinarith
      rcases hx0 with ⟨h0a, h0b⟩; rcases hx1 with ⟨h1a, h1b⟩
      interval_cases h0 : x 0 <;> interval_cases h1 : x 1 <;>
        (try (exfalso; omega)) <;> simp [S]
    · intro hx
      have h1 : nrd (ofCoord basisO2 x) = 1 := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [nrd, TauTrack.GrossZagier.ofCoord_O2] <;> norm_num
      refine ⟨⟨⟨ofCoord basisO2 x, ⟨x, rfl⟩⟩,
          ⟨ofCoord basisO2 ![x 0 - x 1 - x 2, -x 1, -x 2, -x 3], ⟨_, rfl⟩⟩, ?_, ?_⟩, rfl⟩
      · ext1; change ofCoord basisO2 x * ofCoord basisO2 ![x 0 - x 1 - x 2, -x 1, -x 2, -x 3] = 1
        rw [hstar_O2, mul_star_eq_nrd, h1]; rfl
      · ext1; change ofCoord basisO2 ![x 0 - x 1 - x 2, -x 1, -x 2, -x 3] * ofCoord basisO2 x = 1
        rw [hstar_O2]
        have h' : star (ofCoord basisO2 x) * ofCoord basisO2 x = ((nrd (ofCoord basisO2 x) : ℚ) : B11) := by
          ext <;> simp <;> (try unfold nrd) <;> ring
        rw [h', h1]; rfl
  let coordO2 (q : O2) : Fin 4 → ℤ := Classical.choose q.2
  have hcoordO2 : ∀ q : O2, ofCoord basisO2 (coordO2 q) = q.1 := fun q ↦ Classical.choose_spec q.2
  let e : O2ˣ ≃ S :=
    { toFun := fun u ↦ ⟨coordO2 u.1, (hunit_iff (coordO2 u.1)).mp (by
        have h : (⟨ofCoord basisO2 (coordO2 u.1), ⟨_, rfl⟩⟩ : O2) = u.1 := Subtype.ext (hcoordO2 u.1)
        rw [h]; exact u.isUnit)⟩
      invFun := fun ⟨x, hx⟩ ↦ ((hunit_iff x).mpr hx).unit
      left_inv := fun u ↦ by ext1; exact Subtype.ext (hcoordO2 u.1)
      right_inv := fun ⟨x, hx⟩ ↦ by ext1; exact hO2_inj (hcoordO2 _) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hS_card]

private def algHomOfSq {D : ℤ} (δ : B11) (hδ : δ * δ = ((D : ℚ) : B11)) :
    QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11 where
  toFun z := z.re • (1 : B11) + z.im • δ
  map_one' := by
    have h1 : (1 : QuadraticAlgebra ℚ (D : ℚ) 0) = ⟨1, 0⟩ := rfl
    rw [h1]; ext <;> simp
  map_mul' a b := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero]
    rw [add_mul, mul_add, mul_add]
    have h1 : (a.re • (1 : B11)) * (b.re • (1 : B11)) = (a.re * b.re) • (1 : B11) := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, smul_smul]
    have h2 : (a.re • (1 : B11)) * (b.im • δ) = (a.re * b.im) • δ := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, smul_smul]
    have h3 : (a.im • δ) * (b.re • (1 : B11)) = (a.im * b.re) • δ := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul]
    have h4 : (a.im • δ) * (b.im • δ) = ((D : ℚ) * (a.im * b.im)) • (1 : B11) := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hδ, smul_smul]
      ext <;> simp; ring
    rw [h1, h2, h3, h4, add_smul, add_smul, mul_assoc]
    abel
  map_zero' := by
    have h0 : (0 : QuadraticAlgebra ℚ (D : ℚ) 0) = ⟨0, 0⟩ := rfl
    rw [h0]; ext <;> simp
  map_add' a b := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, add_smul]
    abel
  commutes' r := by
    have hr : algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) r = ⟨r, 0⟩ := rfl
    rw [hr]; ext <;> simp [Algebra.algebraMap_eq_smul_one]

private lemma algHomOfSq_omegaD {D : ℤ} (δ : B11) (hδ : δ * δ = ((D : ℚ) : B11)) :
    algHomOfSq δ hδ (omegaD D) = ((D : ℚ) / 2 : ℚ) • 1 + (1 / 2 : ℚ) • δ := by
  simp [algHomOfSq, omegaD]

private lemma algHom_of_emb_O1 {D : ℤ} (_hD_neg : D < 0) (x : embSet basisO1 D) :
    let q := ofCoord basisO1 x.1
    let δ := (2 : ℚ) • q - ((D : ℚ) : B11)
    δ * δ = ((D : ℚ) : B11) ∧ algHomOfSq δ (by
      have hq : q * q - (D : ℚ) • q + (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) = 0 := x.2
      have hq' : q * q = (D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) := by
        calc q * q = (q * q - (D : ℚ) • q + (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11)) +
              ((D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11)) := by abel
          _ = (D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) := by rw [hq, zero_add]
      rw [sub_mul, mul_sub, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, smul_smul, hq']
      ext <;> simp <;> ring) (omegaD D) = q := by
  intro q δ
  have hq : q * q - (D : ℚ) • q + (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) = 0 := x.2
  have hq' : q * q = (D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) := by
    calc q * q = (q * q - (D : ℚ) • q + (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11)) +
          ((D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11)) := by abel
      _ = (D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) := by rw [hq, zero_add]
  have hsq : δ * δ = ((D : ℚ) : B11) := by
    dsimp [δ]
    rw [sub_mul, mul_sub, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, smul_smul, hq']
    ext <;> simp <;> ring
  refine ⟨hsq, ?_⟩
  rw [algHomOfSq_omegaD]
  dsimp [δ]
  ext <;> simp; ring

private noncomputable def embSetO1Equiv {D : ℤ} (_hD_neg : D < 0) :
    embSet basisO1 D ≃ { φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11 // φ (omegaD D) ∈ O1 } where
  toFun x := ⟨algHomOfSq ((2 : ℚ) • ofCoord basisO1 x.1 - ((D : ℚ) : B11))
    (algHom_of_emb_O1 _hD_neg x).1, by
      rw [(algHom_of_emb_O1 _hD_neg x).2]; exact ⟨x.1, rfl⟩⟩
  invFun φ := ⟨coordO1Equiv.symm ⟨φ.1 (omegaD D), φ.2⟩, by
    unfold embSet
    simp only [Set.mem_ofPred_eq]
    have hmem : ofCoord basisO1 (coordO1Equiv.symm ⟨φ.1 (omegaD D), φ.2⟩) = φ.1 (omegaD D) :=
      congrArg Subtype.val (coordO1Equiv.apply_symm_apply ⟨φ.1 (omegaD D), φ.2⟩)
    have hc : (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ) : B11)) =
        φ.1 (⟨((D ^ 2 - D : ℤ) : ℚ) / 4, 0⟩) := by
      ext <;> simp [Algebra.algebraMap_eq_smul_one]
    rw [hmem, ← map_mul, ← map_smul, hc, ← map_sub, ← map_add, omegaD_sq, map_zero]⟩
  left_inv x := by
    ext1; apply ofCoord_O1_injective
    have hmem : ofCoord basisO1 (coordO1Equiv.symm ⟨algHomOfSq ((2 : ℚ) • ofCoord basisO1 x.1 -
          ((D : ℚ) : B11)) (algHom_of_emb_O1 _hD_neg x).1 (omegaD D),
          by rw [(algHom_of_emb_O1 _hD_neg x).2]; exact ⟨x.1, rfl⟩⟩) =
        algHomOfSq ((2 : ℚ) • ofCoord basisO1 x.1 - ((D : ℚ) : B11))
          (algHom_of_emb_O1 _hD_neg x).1 (omegaD D) :=
      congrArg Subtype.val (coordO1Equiv.apply_symm_apply _)
    rw [hmem, (algHom_of_emb_O1 _hD_neg x).2]
  right_inv φ := by
    ext1
    apply AlgHom.ext; intro z
    have hmem : ofCoord basisO1 (coordO1Equiv.symm ⟨φ.1 (omegaD D), φ.2⟩) = φ.1 (omegaD D) :=
      congrArg Subtype.val (coordO1Equiv.apply_symm_apply ⟨φ.1 (omegaD D), φ.2⟩)
    have h_om : algHomOfSq ((2 : ℚ) • ofCoord basisO1 (coordO1Equiv.symm ⟨φ.1 (omegaD D), φ.2⟩) -
        ((D : ℚ) : B11)) (algHom_of_emb_O1 _hD_neg ⟨coordO1Equiv.symm ⟨φ.1 (omegaD D), φ.2⟩, by
          unfold embSet; simp only [Set.mem_ofPred_eq]
          have hc : (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ) : B11)) =
              φ.1 (⟨((D ^ 2 - D : ℤ) : ℚ) / 4, 0⟩) := by
            ext <;> simp [Algebra.algebraMap_eq_smul_one]
          rw [hmem, ← map_mul, ← map_smul, hc, ← map_sub, ← map_add, omegaD_sq, map_zero]⟩).1
        (omegaD D) = φ.1 (omegaD D) := by
      rw [algHomOfSq_omegaD, hmem]
      ext <;> simp; ring
    have hz : z = algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) z.re +
        (2 * z.im) • (omegaD D - algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) ((D : ℚ) / 2)) := by
      change z = ⟨z.re, 0⟩ + (2 * z.im) • (omegaD D - ⟨(D : ℚ) / 2, 0⟩)
      ext <;> simp [omegaD]; ring
    conv_lhs => rw [hz]
    conv_rhs => rw [hz]
    simp only [map_add, map_sub, map_smul, AlgHom.commutes, h_om]

private lemma ofCoord_O2_injective : Function.Injective (ofCoord basisO2) := by
  intro x y hxy
  have h0 := congrArg QuaternionAlgebra.re hxy
  have h1 := congrArg QuaternionAlgebra.imI hxy
  have h2 := congrArg QuaternionAlgebra.imJ hxy
  have h3 := congrArg QuaternionAlgebra.imK hxy
  simp only [TauTrack.GrossZagier.ofCoord_O2] at h0 h1 h2 h3
  ext i; fin_cases i
  · exact_mod_cast (by linarith : (x 0 : ℚ) = y 0)
  · exact_mod_cast (by linarith : (x 1 : ℚ) = y 1)
  · exact_mod_cast (by linarith : (x 2 : ℚ) = y 2)
  · exact_mod_cast (by linarith : (x 3 : ℚ) = y 3)

private noncomputable def coordO2Equiv : O2 ≃+ (Fin 4 → ℤ) where
  toFun q := Classical.choose q.2
  invFun x := ⟨ofCoord basisO2 x, ⟨x, rfl⟩⟩
  left_inv q := Subtype.ext (Classical.choose_spec q.2)
  right_inv x := ofCoord_O2_injective (Classical.choose_spec (⟨x, rfl⟩ : ofCoord basisO2 x ∈ O2))
  map_add' a b := ofCoord_O2_injective (by
    rw [ofCoord_add, Classical.choose_spec a.2, Classical.choose_spec b.2,
      Classical.choose_spec (a + b).2]; rfl)

private lemma algHom_of_emb_O2 {D : ℤ} (_hD_neg : D < 0) (x : embSet basisO2 D) :
    let q := ofCoord basisO2 x.1
    let δ := (2 : ℚ) • q - ((D : ℚ) : B11)
    δ * δ = ((D : ℚ) : B11) ∧ algHomOfSq δ (by
      have hq : q * q - (D : ℚ) • q + (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) = 0 := x.2
      have hq' : q * q = (D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) := by
        calc q * q = (q * q - (D : ℚ) • q + (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11)) +
              ((D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11)) := by abel
          _ = (D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) := by rw [hq, zero_add]
      rw [sub_mul, mul_sub, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, smul_smul, hq']
      ext <;> simp <;> ring) (omegaD D) = q := by
  intro q δ
  have hq : q * q - (D : ℚ) • q + (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) = 0 := x.2
  have hq' : q * q = (D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) := by
    calc q * q = (q * q - (D : ℚ) • q + (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11)) +
          ((D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11)) := by abel
      _ = (D : ℚ) • q - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) := by rw [hq, zero_add]
  have hsq : δ * δ = ((D : ℚ) : B11) := by
    dsimp [δ]
    rw [sub_mul, mul_sub, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, smul_smul, hq']
    ext <;> simp <;> ring
  refine ⟨hsq, ?_⟩
  rw [algHomOfSq_omegaD]
  dsimp [δ]
  ext <;> simp; ring

private noncomputable def embSetO2Equiv {D : ℤ} (_hD_neg : D < 0) :
    embSet basisO2 D ≃ { φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11 // φ (omegaD D) ∈ O2 } where
  toFun x := ⟨algHomOfSq ((2 : ℚ) • ofCoord basisO2 x.1 - ((D : ℚ) : B11))
    (algHom_of_emb_O2 _hD_neg x).1, by
      rw [(algHom_of_emb_O2 _hD_neg x).2]; exact ⟨x.1, rfl⟩⟩
  invFun φ := ⟨coordO2Equiv ⟨φ.1 (omegaD D), φ.2⟩, by
    unfold embSet
    simp only [Set.mem_ofPred_eq]
    have hmem : ofCoord basisO2 (coordO2Equiv ⟨φ.1 (omegaD D), φ.2⟩) = φ.1 (omegaD D) :=
      congrArg Subtype.val (coordO2Equiv.symm_apply_apply ⟨φ.1 (omegaD D), φ.2⟩)
    have hc : (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ) : B11)) =
        φ.1 (⟨((D ^ 2 - D : ℤ) : ℚ) / 4, 0⟩) := by
      ext <;> simp [Algebra.algebraMap_eq_smul_one]
    rw [hmem, ← map_mul, ← map_smul, hc, ← map_sub, ← map_add, omegaD_sq, map_zero]⟩
  left_inv x := by
    ext1; apply ofCoord_O2_injective
    have hmem : ofCoord basisO2 (coordO2Equiv ⟨algHomOfSq ((2 : ℚ) • ofCoord basisO2 x.1 -
          ((D : ℚ) : B11)) (algHom_of_emb_O2 _hD_neg x).1 (omegaD D),
          by rw [(algHom_of_emb_O2 _hD_neg x).2]; exact ⟨x.1, rfl⟩⟩) =
        algHomOfSq ((2 : ℚ) • ofCoord basisO2 x.1 - ((D : ℚ) : B11))
          (algHom_of_emb_O2 _hD_neg x).1 (omegaD D) :=
      congrArg Subtype.val (coordO2Equiv.symm_apply_apply _)
    rw [hmem, algHomOfSq_omegaD]
    ext <;> simp; ring
  right_inv φ := by
    ext1
    apply AlgHom.ext; intro z
    have hz : z = algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) z.re +
        (2 * z.im) • (omegaD D - algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) ((D : ℚ) / 2)) := by
      change z = ⟨z.re, 0⟩ + (2 * z.im) • (omegaD D - ⟨(D : ℚ) / 2, 0⟩)
      ext <;> simp [omegaD]; ring
    have hmem : ofCoord basisO2 (coordO2Equiv ⟨φ.1 (omegaD D), φ.2⟩) = φ.1 (omegaD D) :=
      congrArg Subtype.val (coordO2Equiv.symm_apply_apply ⟨φ.1 (omegaD D), φ.2⟩)
    have h_om : algHomOfSq ((2 : ℚ) • ofCoord basisO2 (coordO2Equiv ⟨φ.1 (omegaD D), φ.2⟩) -
        ((D : ℚ) : B11)) (algHom_of_emb_O2 _hD_neg ⟨coordO2Equiv ⟨φ.1 (omegaD D), φ.2⟩, by
          unfold embSet; simp only [Set.mem_ofPred_eq]
          have hc : (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ) : B11)) =
              φ.1 (⟨((D ^ 2 - D : ℤ) : ℚ) / 4, 0⟩) := by
            ext <;> simp [Algebra.algebraMap_eq_smul_one]
          rw [hmem, ← map_mul, ← map_smul, hc, ← map_sub, ← map_add, omegaD_sq, map_zero]⟩).1
        (omegaD D) = φ.1 (omegaD D) := by
      rw [algHomOfSq_omegaD, hmem]
      ext <;> simp; ring
    conv_lhs => rw [hz]
    conv_rhs => rw [hz]
    simp only [map_add, map_sub, map_smul, AlgHom.commutes, h_om]

/-- The element `j` of norm 11 normalizing both `O₁` and `O₂`. -/
private def j11 : B11 := ⟨0, 0, 1, 0⟩

private lemma j11_sq : j11 * j11 = (⟨-11, 0, 0, 0⟩ : B11) := by
  ext <;> simp [j11]

private lemma nrd_j11 : nrd j11 = 11 := by
  simp [nrd, j11]

private lemma j11_mem_O1 : j11 ∈ O1 := ⟨![-1, 0, 2, 0], by ext <;> simp [j11, TauTrack.GrossZagier.ofCoord_O1]⟩

private lemma j11_mem_O2 : j11 ∈ O2 :=
  ⟨![0, -1, 1, 1], by ext <;> simp [j11, TauTrack.GrossZagier.ofCoord_O2] <;> norm_num⟩

private noncomputable def j11ConjHom : B11 →ₐ[ℚ] B11 where
  toFun x := (-1 / 11 : ℚ) • (j11 * x * j11)
  map_one' := by rw [mul_one, j11_sq]; ext <;> simp
  map_mul' x y := by
    have hsq : j11 * j11 = (-11 : ℚ) • (1 : B11) := by rw [j11_sq]; ext <;> simp
    have h1 : j11 * (x * y) * j11 = (-1 / 11 : ℚ) • ((j11 * x * j11) * (j11 * y * j11)) := by
      calc j11 * (x * y) * j11
          = (-1 / 11 : ℚ) • (j11 * x * ((-11 : ℚ) • (1 : B11)) * y * j11) := by
              simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, mul_one, mul_assoc]
              norm_num
        _ = (-1 / 11 : ℚ) • ((j11 * x * j11) * (j11 * y * j11)) := by
              rw [← hsq]; simp only [mul_assoc]
    rw [h1, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul, smul_add]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      mul_one, j11_sq, smul_smul]
    ext <;> simp; ring

private noncomputable def j11Conj : B11 ≃ₐ[ℚ] B11 :=
  AlgEquiv.ofAlgHom j11ConjHom j11ConjHom
    (AlgHom.ext fun x ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, j11ConjHom, AlgHom.coe_mk,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
      have hsq : j11 * j11 = (-11 : ℚ) • (1 : B11) := by rw [j11_sq]; ext <;> simp
      calc (-1 / 11 * (-1 / 11) : ℚ) • (j11 * (j11 * x * j11) * j11)
          = (1 / 121 : ℚ) • ((j11 * j11) * x * (j11 * j11)) := by
              simp only [mul_assoc]; congr 1; norm_num
        _ = x := by
              rw [hsq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, smul_smul,
                smul_smul]
              norm_num)
    (AlgHom.ext fun x ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, j11ConjHom, AlgHom.coe_mk,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
      have hsq : j11 * j11 = (-11 : ℚ) • (1 : B11) := by rw [j11_sq]; ext <;> simp
      calc (-1 / 11 * (-1 / 11) : ℚ) • (j11 * (j11 * x * j11) * j11)
          = (1 / 121 : ℚ) • ((j11 * j11) * x * (j11 * j11)) := by
              simp only [mul_assoc]; congr 1; norm_num
        _ = x := by
              rw [hsq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, smul_smul,
                smul_smul]
              norm_num)

private lemma j11Conj_O1 {x : B11} (hx : x ∈ O1) : j11Conj x ∈ O1 := by
  obtain ⟨v, rfl⟩ := hx
  refine ⟨![v 0, -v 1, v 2, -v 3], ?_⟩
  change ofCoord basisO1 _ = (-1 / 11 : ℚ) • (j11 * ofCoord basisO1 v * j11)
  ext <;> simp [j11, TauTrack.GrossZagier.ofCoord_O1] <;> ring

private lemma j11Conj_O2 {x : B11} (hx : x ∈ O2) : j11Conj x ∈ O2 := by
  obtain ⟨v, rfl⟩ := hx
  refine ⟨![v 0 - v 1 - v 2, -v 1 - v 2 - v 3, v 3, v 2], ?_⟩
  change ofCoord basisO2 _ = (-1 / 11 : ℚ) • (j11 * ofCoord basisO2 v * j11)
  ext <;> (simp [j11, TauTrack.GrossZagier.ofCoord_O2]; ring)

private def invB11 (x : B11) : B11 := (nrd x)⁻¹ • star x

private lemma mul_invB11 {x : B11} (hx : x ≠ 0) : x * invB11 x = 1 := by
  rw [invB11, Algebra.mul_smul_comm, mul_star_eq_nrd]
  have hn : nrd x ≠ 0 := (nrd_pos_B11 hx).ne'
  ext <;> simp [hn]

private lemma invB11_mul {x : B11} (hx : x ≠ 0) : invB11 x * x = 1 := by
  rw [invB11, Algebra.smul_mul_assoc]
  have hsq : star x * x = ⟨nrd x, 0, 0, 0⟩ := by
    ext <;> simp [nrd] <;> ring
  rw [hsq]
  have hn : nrd x ≠ 0 := (nrd_pos_B11 hx).ne'
  ext <;> simp [hn]

private noncomputable def conjB11 {x : B11} (hx : x ≠ 0) : B11 ≃ₐ[ℚ] B11 :=
  AlgEquiv.ofAlgHom
    { toFun := fun z ↦ x * z * invB11 x
      map_one' := by rw [mul_one, mul_invB11 hx]
      map_mul' a b := by
        calc x * (a * b) * invB11 x
            = x * a * b * invB11 x := by simp only [mul_assoc]
          _ = x * a * (invB11 x * x) * b * invB11 x := by rw [invB11_mul hx, mul_one]
          _ = (x * a * invB11 x) * (x * b * invB11 x) := by simp only [mul_assoc]
      map_zero' := by simp
      map_add' a b := by simp [mul_add, add_mul]
      commutes' r := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          mul_one, mul_invB11 hx] }
    { toFun := fun z ↦ invB11 x * z * x
      map_one' := by rw [mul_one, invB11_mul hx]
      map_mul' a b := by
        calc invB11 x * (a * b) * x
            = invB11 x * a * b * x := by simp only [mul_assoc]
          _ = invB11 x * a * (x * invB11 x) * b * x := by rw [mul_invB11 hx, mul_one]
          _ = (invB11 x * a * x) * (invB11 x * b * x) := by simp only [mul_assoc]
      map_zero' := by simp
      map_add' a b := by simp [mul_add, add_mul]
      commutes' r := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          mul_one, invB11_mul hx] }
    (AlgHom.ext fun z ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgHom.coe_mk, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk]
      calc x * (invB11 x * z * x) * invB11 x
          = (x * invB11 x) * z * (x * invB11 x) := by simp only [mul_assoc]
        _ = z := by rw [mul_invB11 hx, one_mul, mul_one])
    (AlgHom.ext fun z ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgHom.coe_mk, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk]
      calc invB11 x * (x * z * invB11 x) * x
          = (invB11 x * x) * z * (invB11 x * x) := by simp only [mul_assoc]
        _ = z := by rw [invB11_mul hx, one_mul, mul_one])

private lemma I12_11_mul_O2 {a y : B11} (ha : a ∈ I12_11) (hy : y ∈ O2) : a * y ∈ I12_11 := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hy
  refine ⟨![u 0 * v 0 + u 0 * v 3 + 2 * u 1 * v 2 + 2 * u 1 * v 3 +
      u 2 * v 1 + u 2 * v 2 + u 2 * v 3 + 2 * u 3 * v 2,
    -2 * u 0 * v 2 - 2 * u 0 * v 3 + u 1 * v 0 - u 1 * v 2 - 2 * u 2 * v 2 + u 3 * v 1 + u 3 * v 3,
    -u 0 * v 1 - u 0 * v 3 - 2 * u 1 * v 3 + u 2 * v 0 - u 2 * v 1 - u 2 * v 2 - u 2 * v 3 -
      2 * u 3 * v 2 - 2 * u 3 * v 3,
    2 * u 0 * v 3 - u 1 * v 1 + 2 * u 2 * v 2 + 2 * u 2 * v 3 + u 3 * v 0 - u 3 * v 1], ?_⟩
  ext <;> (simp [ofCoord_I12_11, TauTrack.GrossZagier.ofCoord_O2]; ring)

private lemma mul_mem_I12_11_iff_mem_O2 (y : B11) :
    (∀ a ∈ I12_11, a * y ∈ I12_11) ↔ y ∈ O2 := by
  refine ⟨fun h ↦ ?_, fun hy a ha ↦ I12_11_mul_O2 ha hy⟩
  obtain ⟨c, hc⟩ := h (ofCoord basisI12_11 ![1, 0, 0, 0]) ⟨_, rfl⟩
  obtain ⟨d, hd⟩ := h (ofCoord basisI12_11 ![0, 1, 0, 0]) ⟨_, rfl⟩
  have h2y : (2 : ℚ) • y = ofCoord basisI12_11 c := by
    have h0 : ofCoord basisI12_11 ![1, 0, 0, 0] = (2 : ℚ) • (1 : B11) := by
      ext <;> simp [ofCoord_I12_11]
    rw [h0, Algebra.smul_mul_assoc, one_mul] at hc
    exact hc.symm
  have hy_re : y.re = (c 0 : ℚ) + (c 1 : ℚ) / 4 + (c 2 : ℚ) / 2 := by
    have := congrArg QuaternionAlgebra.re h2y
    simp only [QuaternionAlgebra.re_smul, smul_eq_mul, ofCoord_I12_11] at this
    linarith
  have hy_imI : y.imI = (c 1 : ℚ) / 2 + (c 2 : ℚ) / 4 + (c 3 : ℚ) := by
    have := congrArg QuaternionAlgebra.imI h2y
    simp only [QuaternionAlgebra.imI_smul, smul_eq_mul, ofCoord_I12_11] at this
    linarith
  have hy_imJ : y.imJ = -((c 1 : ℚ) / 4) := by
    have := congrArg QuaternionAlgebra.imJ h2y
    simp only [QuaternionAlgebra.imJ_smul, smul_eq_mul, ofCoord_I12_11] at this
    linarith
  have hy_imK : y.imK = -((c 2 : ℚ) / 4) := by
    have := congrArg QuaternionAlgebra.imK h2y
    simp only [QuaternionAlgebra.imK_smul, smul_eq_mul, ofCoord_I12_11] at this
    linarith
  have hy_eq : y = ⟨(c 0 : ℚ) + (c 1 : ℚ) / 4 + (c 2 : ℚ) / 2,
      (c 1 : ℚ) / 2 + (c 2 : ℚ) / 4 + (c 3 : ℚ), -((c 1 : ℚ) / 4), -((c 2 : ℚ) / 4)⟩ := by
    ext <;> assumption
  have hd' : (⟨1 / 2, 1, -1 / 2, 0⟩ : B11) * y = ofCoord basisI12_11 d := by
    have h1 : ofCoord basisI12_11 ![0, 1, 0, 0] = ⟨1 / 2, 1, -1 / 2, 0⟩ := by
      ext <;> simp [ofCoord_I12_11]; norm_num
    rw [← h1]; exact hd.symm
  rw [hy_eq] at hd'
  have h1_imJ := congrArg QuaternionAlgebra.imJ hd'
  have h1_imK := congrArg QuaternionAlgebra.imK hd'
  have h1_imI := congrArg QuaternionAlgebra.imI hd'
  simp only [QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
    QuaternionAlgebra.imI_mul, ofCoord_I12_11] at h1_imJ h1_imK h1_imI
  norm_num at h1_imJ h1_imK h1_imI
  have hc1_even : (2 : ℤ) ∣ c 1 := by
    have hq : ((2 * d 1 : ℤ) : ℚ) = ((2 * c 0 + c 1 : ℤ) : ℚ) := by
      push_cast; linarith [h1_imJ]
    have hz : 2 * d 1 = 2 * c 0 + c 1 := by exact_mod_cast hq
    exact ⟨d 1 - c 0, by omega⟩
  obtain ⟨k₁, hk₁⟩ := hc1_even
  have hc3_even : (2 : ℤ) ∣ c 3 := by
    have hd2 : d 2 = -c 3 := by
      have hq : ((d 2 : ℤ) : ℚ) = ((-c 3 : ℤ) : ℚ) := by
        push_cast; linarith [h1_imK]
      exact_mod_cast hq
    have hd1 : d 1 = c 0 + k₁ := by
      have hq : ((2 * d 1 : ℤ) : ℚ) = ((2 * (c 0 + k₁) : ℤ) : ℚ) := by
        have hk₁q : (c 1 : ℚ) = 2 * (k₁ : ℚ) := by exact_mod_cast hk₁
        push_cast; linarith [h1_imJ, hk₁q]
      have hz : 2 * d 1 = 2 * (c 0 + k₁) := by exact_mod_cast hq
      omega
    have hq : ((c 3 + 2 * c 2 : ℤ) : ℚ) = ((2 * d 3 : ℤ) : ℚ) := by
      have hd1q : (d 1 : ℚ) = (c 0 : ℚ) + (k₁ : ℚ) := by exact_mod_cast hd1
      have hd2q : (d 2 : ℚ) = -(c 3 : ℚ) := by exact_mod_cast hd2
      have hk₁q : (c 1 : ℚ) = 2 * (k₁ : ℚ) := by exact_mod_cast hk₁
      push_cast; linarith [h1_imI, hd1q, hd2q, hk₁q]
    have hz : c 3 + 2 * c 2 = 2 * d 3 := by exact_mod_cast hq
    exact ⟨d 3 - c 2, by omega⟩
  obtain ⟨k₃, hk₃⟩ := hc3_even
  refine ⟨![c 0 - k₃, -c 2 - k₃, -k₁ - k₃, k₃], ?_⟩
  rw [hy_eq]
  have hk₁q : (c 1 : ℚ) = 2 * (k₁ : ℚ) := by exact_mod_cast hk₁
  have hk₃q : (c 3 : ℚ) = 2 * (k₃ : ℚ) := by exact_mod_cast hk₃
  ext <;> simp [TauTrack.GrossZagier.ofCoord_O2] <;> linarith

private lemma centralizer_K_in_B11 {D : ℤ} (hD_neg : D < 0)
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11) {z : B11}
    (hz : z * φ ⟨0, 1⟩ = φ ⟨0, 1⟩ * z) : z ∈ Set.range φ := by
  let δ := φ ⟨0, 1⟩
  have hδ_sq : δ * δ = ((D : ℚ) : B11) := by
    have hsq : (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) * ⟨0, 1⟩ =
        algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) (D : ℚ) := by
      ext <;> simp
    rw [← map_mul, hsq, AlgHom.commutes]
    rfl
  have hδ_re : δ.re = 0 := by
    have hD1 : ((D : ℚ) : B11).imI = 0 := rfl
    have hD2 : ((D : ℚ) : B11).imJ = 0 := rfl
    have hD3 : ((D : ℚ) : B11).imK = 0 := rfl
    have h1 := congrArg QuaternionAlgebra.imI hδ_sq
    have h2 := congrArg QuaternionAlgebra.imJ hδ_sq
    have h3 := congrArg QuaternionAlgebra.imK hδ_sq
    simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, hD1, hD2, hD3] at h1 h2 h3
    by_contra hre
    have h2re : 2 * δ.re ≠ 0 := mul_ne_zero two_ne_zero hre
    have hI : δ.imI = 0 :=
      (mul_eq_zero.mp (by linarith : (2 * δ.re) * δ.imI = 0)).resolve_left h2re
    have hJ : δ.imJ = 0 :=
      (mul_eq_zero.mp (by linarith : (2 * δ.re) * δ.imJ = 0)).resolve_left h2re
    have hK : δ.imK = 0 :=
      (mul_eq_zero.mp (by linarith : (2 * δ.re) * δ.imK = 0)).resolve_left h2re
    have h0 := congrArg QuaternionAlgebra.re hδ_sq
    simp only [QuaternionAlgebra.re_mul, hI, hJ, hK] at h0
    have hD_lt : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
    have hre2 : (0 : ℚ) ≤ δ.re * δ.re := mul_self_nonneg δ.re
    have h0' : δ.re * δ.re = (D : ℚ) := by simpa using h0
    linarith
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have hre := congrArg QuaternionAlgebra.re hδ_sq
    rw [h0, zero_mul] at hre
    have hD_lt : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
    simp only [QuaternionAlgebra.re_zero] at hre
    have : ((D : ℚ) : B11).re = (D : ℚ) := rfl
    linarith
  have hI := congrArg QuaternionAlgebra.imI hz
  have hJ := congrArg QuaternionAlgebra.imJ hz
  have hK := congrArg QuaternionAlgebra.imK hz
  simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul] at hI hJ hK
  have h1 : δ.imJ * z.imK = δ.imK * z.imJ := by linarith
  have h2 : δ.imK * z.imI = δ.imI * z.imK := by linarith
  have h3 : δ.imI * z.imJ = δ.imJ * z.imI := by linarith
  have h_im_ne : δ.imI ≠ 0 ∨ δ.imJ ≠ 0 ∨ δ.imK ≠ 0 := by
    by_contra h
    push Not at h
    apply hδ_ne
    ext <;> simp [hδ_re, h.1, h.2.1, h.2.2]
  obtain ⟨c, hcI, hcJ, hcK⟩ : ∃ c : ℚ, z.imI = c * δ.imI ∧ z.imJ = c * δ.imJ ∧ z.imK = c * δ.imK := by
    rcases h_im_ne with h | h | h
    · refine ⟨z.imI / δ.imI, ?_, ?_, ?_⟩
      · field_simp [h]
      · field_simp [h]; linarith
      · field_simp [h]; linarith
    · refine ⟨z.imJ / δ.imJ, ?_, ?_, ?_⟩
      · field_simp [h]; linarith
      · field_simp [h]
      · field_simp [h]; linarith
    · refine ⟨z.imK / δ.imK, ?_, ?_, ?_⟩
      · field_simp [h]; linarith
      · field_simp [h]; linarith
      · field_simp [h]
  refine ⟨⟨z.re, c⟩, ?_⟩
  have hq : (⟨z.re, c⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) =
      algebraMap ℚ _ z.re + c • ⟨0, 1⟩ := by
    change (⟨z.re, c⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = ⟨z.re, 0⟩ + c • ⟨0, 1⟩
    ext <;> simp
  rw [hq, map_add, map_smul, AlgHom.commutes]
  ext <;> simp [hcI, hcJ, hcK, hδ_re, δ]

private lemma exists_conj_of_algHom {D : ℤ} (hD_neg : D < 0)
    (φ₁ φ₂ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11) :
    ∃ b : B11, ∃ hb : b ≠ 0, ∀ α, φ₂ α = conjB11 hb (φ₁ α) := by
  let δ₁ := φ₁ ⟨0, 1⟩
  let δ₂ := φ₂ ⟨0, 1⟩
  have hsq1 : δ₁ * δ₁ = ((D : ℚ) : B11) := by
    have hsq : (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) * ⟨0, 1⟩ =
        algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) (D : ℚ) := by ext <;> simp
    rw [← map_mul, hsq, AlgHom.commutes]; rfl
  have hsq2 : δ₂ * δ₂ = ((D : ℚ) : B11) := by
    have hsq : (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) * ⟨0, 1⟩ =
        algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) (D : ℚ) := by ext <;> simp
    rw [← map_mul, hsq, AlgHom.commutes]; rfl
  have hinter : ∃ b : B11, b ≠ 0 ∧ δ₂ * b = b * δ₁ := by
    by_cases hsum : δ₁ + δ₂ ≠ 0
    · refine ⟨δ₁ + δ₂, hsum, ?_⟩
      calc δ₂ * (δ₁ + δ₂) = δ₂ * δ₁ + δ₂ * δ₂ := mul_add _ _ _
        _ = δ₂ * δ₁ + δ₁ * δ₁ := by rw [hsq2, hsq1]
        _ = (δ₁ + δ₂) * δ₁ := by rw [add_mul]; abel
    · push Not at hsum
      have hδ₂ : δ₂ = -δ₁ := eq_neg_of_add_eq_zero_right hsum
      have hδ₁_ne : δ₁ ≠ 0 := by
        intro h0
        have hre := congrArg QuaternionAlgebra.re hsq1
        rw [h0, zero_mul] at hre
        have hD_lt : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
        have : ((D : ℚ) : B11).re = (D : ℚ) := rfl
        simp only [QuaternionAlgebra.re_zero] at hre
        linarith
      have hδ₁_re : δ₁.re = 0 := by
        have hD1 : ((D : ℚ) : B11).imI = 0 := rfl
        have hD2 : ((D : ℚ) : B11).imJ = 0 := rfl
        have hD3 : ((D : ℚ) : B11).imK = 0 := rfl
        have h1 := congrArg QuaternionAlgebra.imI hsq1
        have h2 := congrArg QuaternionAlgebra.imJ hsq1
        have h3 := congrArg QuaternionAlgebra.imK hsq1
        simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
          QuaternionAlgebra.imK_mul, hD1, hD2, hD3] at h1 h2 h3
        by_contra hre
        have h2re : 2 * δ₁.re ≠ 0 := mul_ne_zero two_ne_zero hre
        have hI : δ₁.imI = 0 :=
          (mul_eq_zero.mp (by linarith : (2 * δ₁.re) * δ₁.imI = 0)).resolve_left h2re
        have hJ : δ₁.imJ = 0 :=
          (mul_eq_zero.mp (by linarith : (2 * δ₁.re) * δ₁.imJ = 0)).resolve_left h2re
        have hK : δ₁.imK = 0 :=
          (mul_eq_zero.mp (by linarith : (2 * δ₁.re) * δ₁.imK = 0)).resolve_left h2re
        have h0 := congrArg QuaternionAlgebra.re hsq1
        simp only [QuaternionAlgebra.re_mul, hI, hJ, hK] at h0
        have hD_lt : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
        have hre2 : (0 : ℚ) ≤ δ₁.re * δ₁.re := mul_self_nonneg δ₁.re
        have h0' : δ₁.re * δ₁.re = (D : ℚ) := by simpa using h0
        linarith
      have h_anti : ∀ e : B11, e * δ₁ - δ₁ * e ≠ 0 →
          ∃ b : B11, b ≠ 0 ∧ δ₂ * b = b * δ₁ := by
        intro e he
        refine ⟨e * δ₁ - δ₁ * e, he, ?_⟩
        rw [hδ₂, neg_mul]
        have hcancel : (e * δ₁ - δ₁ * e) * δ₁ = - (δ₁ * (e * δ₁ - δ₁ * e)) := by
          calc (e * δ₁ - δ₁ * e) * δ₁ = e * (δ₁ * δ₁) - δ₁ * e * δ₁ := by
                rw [sub_mul, mul_assoc]
            _ = e * ((D : ℚ) : B11) - δ₁ * e * δ₁ := by rw [hsq1]
            _ = ((D : ℚ) : B11) * e - δ₁ * e * δ₁ := by
                congr 1; ext <;> simp <;> ring
            _ = (δ₁ * δ₁) * e - δ₁ * e * δ₁ := by rw [hsq1]
            _ = - (δ₁ * (e * δ₁ - δ₁ * e)) := by
                rw [mul_sub, mul_assoc, mul_assoc]; abel
        exact hcancel.symm
      by_cases hi : (⟨0, 1, 0, 0⟩ : B11) * δ₁ - δ₁ * ⟨0, 1, 0, 0⟩ ≠ 0
      · exact h_anti ⟨0, 1, 0, 0⟩ hi
      · by_cases hj : (⟨0, 0, 1, 0⟩ : B11) * δ₁ - δ₁ * ⟨0, 0, 1, 0⟩ ≠ 0
        · exact h_anti ⟨0, 0, 1, 0⟩ hj
        · by_cases hk : (⟨0, 0, 0, 1⟩ : B11) * δ₁ - δ₁ * ⟨0, 0, 0, 1⟩ ≠ 0
          · exact h_anti ⟨0, 0, 0, 1⟩ hk
          · exfalso
            push Not at hi hj hk
            have hi' := congrArg QuaternionAlgebra.imJ hi
            have hj' := congrArg QuaternionAlgebra.imK hj
            have hk' := congrArg QuaternionAlgebra.imI hk
            simp at hi' hj' hk'
            apply hδ₁_ne
            ext <;> simp [hδ₁_re] <;> linarith
  obtain ⟨b, hb0, hb⟩ := hinter
  refine ⟨b, hb0, fun α ↦ ?_⟩
  have hα : α = algebraMap ℚ _ α.re + α.im • ⟨0, 1⟩ := by
    change α = ⟨α.re, 0⟩ + α.im • ⟨0, 1⟩
    ext <;> simp
  rw [hα, map_add, map_smul, AlgHom.commutes, map_add, map_smul, AlgHom.commutes]
  have hδ₂ : δ₂ = conjB11 hb0 δ₁ := by
    change δ₂ = b * δ₁ * invB11 b
    rw [← hb, mul_assoc, mul_invB11 hb0, mul_one]
  change (algebraMap ℚ B11) α.re + α.im • δ₂ =
    conjB11 hb0 ((algebraMap ℚ B11) α.re + α.im • δ₁)
  rw [hδ₂, map_add, map_smul, AlgEquiv.commutes]

private lemma nrd_ne_eleven {D : ℤ} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D)
    (hchi : TauTrack.S75.TwistFricke.chiD hD_fund 11 = -1)
    (α : QuadraticAlgebra ℚ (D : ℚ) 0) :
    α.re ^ 2 - (D : ℚ) * α.im ^ 2 ≠ 11 := by
  intro h
  have hleg : legendreSym 11 D = -1 := by
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact chiD_eval_eq_legendreSym hD_fund (by decide) hchi
  have hnotsq : ¬ IsSquare (D : ZMod 11) := by
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact (legendreSym.eq_neg_one_iff 11).mp hleg
  let M : ℕ := α.re.den * α.im.den
  have hM0 : M ≠ 0 := Nat.mul_ne_zero α.re.den_nz α.im.den_nz
  let x : ℤ := α.re.num * α.im.den
  let y : ℤ := α.im.num * α.re.den
  let z : ℤ := M
  have hrat : ((x : ℚ) / z) ^ 2 - (D : ℚ) * ((y : ℚ) / z) ^ 2 = 11 := by
    have ha : α.re = (x : ℚ) / z := by
      simp only [x, z, M]
      have hare : α.re = (α.re.num : ℚ) / (α.re.den : ℚ) := (Rat.num_div_den α.re).symm
      conv_lhs => rw [hare]
      push_cast
      have : (α.im.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr α.im.den_nz
      field_simp [this]
    have hb : α.im = (y : ℚ) / z := by
      simp only [y, z, M]
      have haim : α.im = (α.im.num : ℚ) / (α.im.den : ℚ) := (Rat.num_div_den α.im).symm
      conv_lhs => rw [haim]
      push_cast
      have : (α.re.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr α.re.den_nz
      field_simp [this]
    rw [← ha, ← hb, h]
  have hz0 : z ≠ 0 := Int.natCast_ne_zero.mpr hM0
  have hint : x ^ 2 - D * y ^ 2 = 11 * z ^ 2 := by
    have hz0q : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz0
    have hq : ((x ^ 2 - D * y ^ 2 : ℤ) : ℚ) = ((11 * z ^ 2 : ℤ) : ℚ) := by
      field_simp [hz0q] at hrat
      push_cast
      linarith
    exact_mod_cast hq
  clear h hrat
  have hmain : ∀ n : ℕ, ∀ x y z : ℤ, z.natAbs = n → z ≠ 0 → x ^ 2 - D * y ^ 2 = 11 * z ^ 2 → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x y z hn hz0 hint
      by_cases hxy : (11 : ℤ) ∣ x ∧ (11 : ℤ) ∣ y
      · rcases hxy with ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩
        have hz2 : (11 : ℤ) ∣ z ^ 2 := ⟨x' ^ 2 - D * y' ^ 2, by linarith⟩
        have hz11 : (11 : ℤ) ∣ z := by
          have hp : Prime (11 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
          exact hp.dvd_of_dvd_pow hz2
        obtain ⟨z', rfl⟩ := hz11
        have hz'0 : z' ≠ 0 := by intro h0; subst h0; simp at hz0
        have hlt : z'.natAbs < n := by
          rw [← hn, Int.natAbs_mul]
          have h11abs : (11 : ℤ).natAbs = 11 := by decide
          rw [h11abs]
          have : 0 < z'.natAbs := Int.natAbs_pos.mpr hz'0
          omega
        exact ih z'.natAbs hlt x' y' z' rfl hz'0 (by linarith)
      · have hmod : (x : ZMod 11) ^ 2 = (D : ZMod 11) * (y : ZMod 11) ^ 2 := by
          have h1 := congrArg (Int.cast : ℤ → ZMod 11) hint
          push_cast at h1
          have h11 : (11 : ZMod 11) = 0 := by decide
          rw [h11, zero_mul] at h1
          exact sub_eq_zero.mp h1
        have hy0 : (y : ZMod 11) ≠ 0 := by
          intro hy
          rw [hy, zero_pow (by decide), mul_zero] at hmod
          have hx0 : (x : ZMod 11) = 0 := sq_eq_zero_iff.mp hmod
          have h11x : (11 : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x 11).mp hx0
          have h11y : (11 : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y 11).mp hy
          exact hxy ⟨h11x, h11y⟩
        apply hnotsq
        refine ⟨(x : ZMod 11) * (y : ZMod 11)⁻¹, ?_⟩
        have : Fact (Nat.Prime 11) := ⟨by decide⟩
        calc (D : ZMod 11) = (x : ZMod 11) ^ 2 * ((y : ZMod 11) ^ 2)⁻¹ := by
              rw [hmod, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hy0), mul_one]
          _ = ((x : ZMod 11) * (y : ZMod 11)⁻¹) * ((x : ZMod 11) * (y : ZMod 11)⁻¹) := by
              ring
  exact hmain z.natAbs x y z rfl hz0 hint

private lemma exists_base_emb_11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D)
    (hchi : TauTrack.S75.TwistFricke.chiD hD_fund 11 = -1) :
    ∃ (i₀ : Bool) (φ₀ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11),
      (if i₀ then φ₀ (omegaD D) ∈ O2 else φ₀ (omegaD D) ∈ O1) := by
  obtain ⟨δ₀, hδ₀_re, hδ₀_nrd⟩ := exists_pure_im_nrd_eq_B11 hD_neg hD_fund hchi
  have hδ₀_sq : δ₀ * δ₀ = ((D : ℚ) : B11) := by
    have hmul := mul_star_eq_nrd δ₀
    have hst : star δ₀ = -δ₀ := by ext <;> simp [hδ₀_re]
    rw [hst, mul_neg, hδ₀_nrd] at hmul
    have h1 := congrArg Neg.neg hmul
    simp only [neg_neg] at h1
    rw [h1]
    ext <;> simp
  let φ_raw := algHomOfSq δ₀ hδ₀_sq
  let w := φ_raw (omegaD D)
  have hw_sq : w * w - (D : ℚ) • w +
      (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) = 0 := by
    have h1 := congrArg φ_raw (omegaD_sq D)
    rw [map_zero, map_add, map_sub, map_mul, map_smul] at h1
    have hc : φ_raw (⟨((D ^ 2 - D : ℤ) : ℚ) / 4, 0⟩) =
        (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) := by
      ext <;> simp [Algebra.algebraMap_eq_smul_one]
    rwa [hc] at h1
  let d : ℕ := w.re.den * w.imI.den * w.imJ.den * w.imK.den
  let M : ℕ := 2 * d
  have hM0 : M ≠ 0 := by
    have h1 := w.re.den_nz
    have h2 := w.imI.den_nz
    have h3 := w.imJ.den_nz
    have h4 := w.imK.den_nz
    positivity
  have hMw : (M : ℚ) • w ∈ O1 := by
    have hmul : ∀ (q : ℚ) (k : ℕ), k ∣ d → ∃ z : ℤ, (q.den : ℕ) = k → (M : ℚ) * q = 2 * (z : ℚ) := by
      intro q k hk
      refine ⟨(d / k : ℕ) * q.num, fun hqk ↦ ?_⟩
      have hd_eq : d = (d / k) * q.den := by rw [hqk]; exact (Nat.div_mul_cancel hk).symm
      have hq' : (q.den : ℚ) * q = q.num := by
        have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
        conv_lhs => rhs; rw [hq_eq]
        have : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        field_simp [this]
      calc (M : ℚ) * q = 2 * ((d : ℚ) * q) := by simp only [M, Nat.cast_mul, Nat.cast_ofNat]; ring
        _ = 2 * (((d / k : ℕ) : ℚ) * ((q.den : ℚ) * q)) := by
              conv_lhs => rw [hd_eq]
              simp only [Nat.cast_mul]
              ring
        _ = 2 * (((((d / k : ℕ) : ℤ) * q.num : ℤ) : ℚ)) := by
              rw [hq']; simp only [Int.cast_mul, Int.cast_natCast]
    obtain ⟨z0, hz0⟩ := hmul w.re w.re.den (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    obtain ⟨z1, hz1⟩ := hmul w.imI w.imI.den (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    obtain ⟨z2, hz2⟩ := hmul w.imJ w.imJ.den (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    obtain ⟨z3, hz3⟩ := hmul w.imK w.imK.den (dvd_mul_left _ _)
    have h0 := hz0 rfl
    have h1 := hz1 rfl
    have h2 := hz2 rfl
    have h3 := hz3 rfl
    refine ⟨![2 * z0 - 2 * z2, 2 * z1 - 2 * z3, 4 * z2, 4 * z3], ?_⟩
    ext <;> simp [TauTrack.GrossZagier.ofCoord_O1, h0, h1, h2, h3] <;> ring
  have hdvd4 : (4 : ℤ) ∣ D ^ 2 - D := by
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨_, _⟩ | ⟨_, _⟩
    · have : D = 4 * (D / 4) + 1 := by omega
      rw [this]; exact ⟨4 * (D / 4) ^ 2 + D / 4, by ring⟩
    · have : D = 4 * (D / 4) := by omega
      rw [this]; exact ⟨4 * (D / 4) ^ 2 - D / 4, by ring⟩
  let c : ℤ := (D ^ 2 - D) / 4
  have hc : (c : ℚ) = ((D : ℚ) ^ 2 - (D : ℚ)) / 4 := by
    have : (4 : ℤ) * c = D ^ 2 - D := Int.mul_ediv_cancel' hdvd4
    exact_mod_cast (by linarith [show (4 : ℚ) * (c : ℚ) = ((D : ℚ) ^ 2 - (D : ℚ)) by exact_mod_cast this] :
      (c : ℚ) = ((D : ℚ) ^ 2 - (D : ℚ)) / 4)
  let L : AddSubgroup B11 :=
    { carrier := { z : B11 | ∃ a b : B11, a ∈ O1 ∧ b ∈ O1 ∧ z = (M : ℚ) • a + b * ((M : ℚ) • w) }
      zero_mem' := ⟨0, 0, O1.zero_mem, O1.zero_mem, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, ha₁, hb₁, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, rfl⟩
        refine ⟨a₁ + a₂, b₁ + b₂, O1.add_mem ha₁ ha₂, O1.add_mem hb₁ hb₂, ?_⟩
        rw [smul_add, add_mul]; abel
      neg_mem' := by
        rintro _ ⟨a, b, ha, hb, rfl⟩
        refine ⟨-a, -b, O1.neg_mem ha, O1.neg_mem hb, ?_⟩
        rw [smul_neg, neg_mul]; abel }
  have hL_le : L ≤ O1.toAddSubgroup := by
    rintro z ⟨a, b, ha, hb, rfl⟩
    have hMa : (M : ℚ) • a ∈ O1 := by
      rw [show (M : ℚ) • a = (M : ℤ) • a by ext <;> simp]
      exact O1.toAddSubgroup.zsmul_mem ha M
    exact O1.add_mem hMa (O1.mul_mem hb hMw)
  have hL_mul : ∀ r ∈ O1, ∀ z ∈ L, r * z ∈ L := by
    rintro r hr z ⟨a, b, ha, hb, rfl⟩
    refine ⟨r * a, r * b, O1.mul_mem hr ha, O1.mul_mem hr hb, ?_⟩
    rw [mul_add, Algebra.mul_smul_comm, mul_assoc]
  have hL_ne : L ≠ ⊥ := by
    intro hbot
    have h1 : (M : ℚ) • (1 : B11) ∈ L := ⟨1, 0, O1.one_mem, O1.zero_mem, by simp⟩
    rw [hbot] at h1
    have hM0q : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM0
    have hre := congrArg QuaternionAlgebra.re h1
    simp [hM0q] at hre
  have hL_w : ∀ z ∈ L, z * w ∈ L := by
    rintro z ⟨a, b, ha, hb, rfl⟩
    have hww : w * w = (D : ℚ) • w - (c : ℚ) • (1 : B11) := by
      have hsub : w * w = (D : ℚ) • w - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) := by
        calc w * w = (w * w - (D : ℚ) • w + (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11)) +
              ((D : ℚ) • w - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11)) := by abel
          _ = (D : ℚ) • w - (((((D : ℚ) ^ 2 - (D : ℚ)) / 4 : ℚ)) : B11) := by rw [hw_sq, zero_add]
      rw [hsub, ← hc]
      ext <;> simp
    refine ⟨-(c : ℤ) • b, a + (D : ℤ) • b, O1.toAddSubgroup.zsmul_mem hb (-c),
      O1.add_mem ha (O1.toAddSubgroup.zsmul_mem hb D), ?_⟩
    have h1 : b * ((M : ℚ) • w) * w = (M : ℚ) • (b * (w * w)) := by
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
    have h2 : (M : ℚ) • (b * ((D : ℚ) • w - (c : ℚ) • (1 : B11))) =
        ((D : ℤ) • b) * ((M : ℚ) • w) + (M : ℚ) • (-(c : ℤ) • b) := by
      ext <;> simp <;> ring
    rw [add_mul, h1, hww, h2, add_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    ext <;> simp <;> ring
  rcases leftIdeal_O1_two_classes L hL_le hL_mul hL_ne with ⟨x, hx, hLx⟩ | ⟨x, hx, hLx⟩
  · refine ⟨false, (conjB11 hx).toAlgHom.comp φ_raw, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, AlgHom.coe_comp,
      Function.comp_apply, AlgEquiv.coe_toAlgHom]
    have hx_mem : x ∈ L := by
      rw [hLx]; exact ⟨1, O1.one_mem, one_mul x⟩
    have hxw_mem : x * w ∈ L := hL_w x hx_mem
    rw [hLx] at hxw_mem
    obtain ⟨r, hr, hrx⟩ := hxw_mem
    dsimp [AddMonoidHom.mulRight] at hrx
    change x * w * invB11 x ∈ O1
    rw [← hrx, mul_assoc, mul_invB11 hx, mul_one]
    exact hr
  · refine ⟨true, (conjB11 hx).toAlgHom.comp φ_raw, ?_⟩
    simp only [↓reduceIte, AlgHom.coe_comp, Function.comp_apply,
      AlgEquiv.coe_toAlgHom]
    rw [← mul_mem_I12_11_iff_mem_O2]
    intro a ha
    have hax_mem : a * x ∈ L := by
      rw [hLx]; exact ⟨a, ha, rfl⟩
    have haxw_mem : a * x * w ∈ L := hL_w (a * x) hax_mem
    rw [hLx] at haxw_mem
    obtain ⟨a', ha', ha'x⟩ := haxw_mem
    dsimp [AddMonoidHom.mulRight] at ha'x
    change a * (x * w * invB11 x) ∈ I12_11
    have heq : a * (x * w * invB11 x) = (a * x * w) * invB11 x := by simp only [mul_assoc]
    rw [heq, ← ha'x, mul_assoc, mul_invB11 hx, mul_one]
    exact ha'

private lemma exists_sq_add_sq_eq_neg_eleven {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ a b : ZMod p, a ^ 2 + b ^ 2 = -11 := by
  have hp_odd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd Fact.out).resolve_left hp2
  let f : ZMod p → ZMod p := fun x ↦ x ^ 2
  let g : ZMod p → ZMod p := fun y ↦ -11 - y ^ 2
  let S₁ : Finset (ZMod p) := Finset.univ.image f
  let S₂ : Finset (ZMod p) := Finset.univ.image g
  have hS₁ : p ≤ 2 * S₁.card := by
    have hfib : ∀ z ∈ S₁, (Finset.univ.filter fun x : ZMod p ↦ f x = z).card ≤ 2 := by
      intro z _
      by_cases hne : (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = z).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₀
        have hle2 : (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = z) ⊆ {x₀, -x₀} := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hdiff : (x - x₀) * (x + x₀) = 0 := by linear_combination hx - hx₀
          rcases mul_eq_zero.mp hdiff with h | h
          · simp [sub_eq_zero.mp h]
          · simp [eq_neg_of_add_eq_zero_left h]
        exact (Finset.card_le_card hle2).trans Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
    have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := S₁)
      (fun x _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ x))
    rw [Finset.card_univ, ZMod.card] at hsum
    have hle : p ≤ ∑ _ ∈ S₁, 2 := le_trans (le_of_eq hsum) (Finset.sum_le_sum hfib)
    simpa [mul_comm] using hle
  have hS₂ : p ≤ 2 * S₂.card := by
    have hfib : ∀ z ∈ S₂, (Finset.univ.filter fun y : ZMod p ↦ g y = z).card ≤ 2 := by
      intro z _
      by_cases hne : (Finset.univ.filter fun y : ZMod p ↦ g y = z).Nonempty
      · obtain ⟨y₀, hy₀⟩ := hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₀
        have hsub : (Finset.univ.filter fun y : ZMod p ↦ g y = z) ⊆ {y₀, -y₀} := by
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          have hsq : (y - y₀) * (y + y₀) = 0 := by
            dsimp [g] at hy hy₀
            linear_combination -(hy - hy₀)
          rcases mul_eq_zero.mp hsq with h | h
          · simp [sub_eq_zero.mp h]
          · simp [eq_neg_of_add_eq_zero_left h]
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
    have hsum := Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ) (t := S₂)
      (fun y _ ↦ Finset.mem_image_of_mem g (Finset.mem_univ y))
    rw [Finset.card_univ, ZMod.card] at hsum
    have hle : p ≤ ∑ _ ∈ S₂, 2 := le_trans (le_of_eq hsum) (Finset.sum_le_sum hfib)
    simpa [mul_comm] using hle
  have hS₁_lt : (p + 1) / 2 ≤ S₁.card := by omega
  have hS₂_lt : (p + 1) / 2 ≤ S₂.card := by omega
  have hinter : ¬ Disjoint S₁ S₂ := by
    intro hdisj
    have hunion : (S₁ ∪ S₂).card = S₁.card + S₂.card := Finset.card_union_of_disjoint hdisj
    have hle : (S₁ ∪ S₂).card ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
    rw [ZMod.card] at hle
    omega
  rw [Finset.not_disjoint_iff] at hinter
  obtain ⟨z, hz1, hz2⟩ := hinter
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hz1
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hz2
  refine ⟨a, b, ?_⟩
  dsimp [f, g] at ha hb
  linear_combination ha - hb

private lemma exists_mat2_rep_O1_mod_2 :
    ∃ ρ : O1 →+* Matrix (Fin 2) (Fin 2) (ZMod 2),
      Function.Surjective ρ ∧
        ∀ x : O1, ρ x = 0 ↔ ∃ y : O1, x = (2 : ℤ) • y := by
    let m0 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; 0, 1]
    let m1 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 0]
    let m2 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 1; 1, 0]
    let m3 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; 1, 1]
    let toMat : O1 → Matrix (Fin 2) (Fin 2) (ZMod 2) := fun x ↦
      let c := coordO1Equiv.symm x
      (c 0 : ZMod 2) • m0 + (c 1 : ZMod 2) • m1 + (c 2 : ZMod 2) • m2 + (c 3 : ZMod 2) • m3
    have h_mul : ∀ x y : O1, toMat (x * y) = toMat x * toMat y := by
      intro x y
      set cx := coordO1Equiv.symm x
      set cy := coordO1Equiv.symm y
      have hx : x.1 = ofCoord basisO1 cx := congrArg Subtype.val (coordO1Equiv.apply_symm_apply x).symm
      have hy : y.1 = ofCoord basisO1 cy := congrArg Subtype.val (coordO1Equiv.apply_symm_apply y).symm
      have hxy : (x * y).1 = ofCoord basisO1 (mulO1 cx cy) := by
        change x.1 * y.1 = ofCoord basisO1 (mulO1 cx cy)
        rw [hx, hy, TauTrack.GrossZagier.ofCoord_mul_O1]
      have hcxy : coordO1Equiv.symm (x * y) = mulO1 cx cy := by
        apply coordO1Equiv.injective
        apply Subtype.ext
        rw [congrArg Subtype.val (coordO1Equiv.apply_symm_apply (x * y)), hxy]
        rfl
      dsimp only [toMat]
      rw [hcxy]
      simp only [mulO1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      generalize (cx 0 : ZMod 2) = x0
      generalize (cx 1 : ZMod 2) = x1
      generalize (cx 2 : ZMod 2) = x2
      generalize (cx 3 : ZMod 2) = x3
      generalize (cy 0 : ZMod 2) = y0
      generalize (cy 1 : ZMod 2) = y1
      generalize (cy 2 : ZMod 2) = y2
      generalize (cy 3 : ZMod 2) = y3
      revert x0 x1 x2 x3 y0 y1 y2 y3
      decide
    have h_one : toMat 1 = 1 := by
      have hc1 : coordO1Equiv.symm (⟨(1 : B11), O1.one_mem⟩ : O1) = ![1, 0, 0, 0] := by
        apply coordO1Equiv.injective; apply Subtype.ext
        rw [congrArg Subtype.val (coordO1Equiv.apply_symm_apply (⟨(1 : B11), O1.one_mem⟩ : O1))]
        change (1 : B11) = ofCoord basisO1 ![1, 0, 0, 0]
        ext <;> simp [TauTrack.GrossZagier.ofCoord_O1]
      have h1_eq : (1 : O1) = ⟨(1 : B11), O1.one_mem⟩ := rfl
      rw [h1_eq]
      dsimp only [toMat]; rw [hc1]
      ext i j; fin_cases i <;> fin_cases j <;> simp [m0, m1, m2, m3]
    have h_add : ∀ x y : O1, toMat (x + y) = toMat x + toMat y := by
      intro x y; dsimp only [toMat]; rw [map_add]
      ext i j; fin_cases i <;> fin_cases j <;> simp [m0, m1, m2, m3] <;> ring
    let ρ : O1 →+* Matrix (Fin 2) (Fin 2) (ZMod 2) :=
      { toFun := toMat
        map_one' := h_one
        map_mul' := h_mul
        map_zero' := by dsimp only [toMat]; rw [map_zero]; simp
        map_add' := h_add }
    refine ⟨ρ, ?_, ?_⟩
    · intro M
      let c0 : ℤ := (M 1 1 + M 0 1 + M 1 0).val
      let c1 : ℤ := (M 0 1 + M 0 0 + M 1 1).val
      let c2 : ℤ := (M 0 0 + M 1 1).val
      let c3 : ℤ := (M 0 1 + M 1 0).val
      refine ⟨coordO1Equiv ![c0, c1, c2, c3], ?_⟩
      change toMat (coordO1Equiv ![c0, c1, c2, c3]) = M
      dsimp only [toMat]
      rw [coordO1Equiv.symm_apply_apply]
      have hc0 : (c0 : ZMod 2) = M 1 1 + M 0 1 + M 1 0 := by
        dsimp only [c0]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hc1 : (c1 : ZMod 2) = M 0 1 + M 0 0 + M 1 1 := by
        dsimp only [c1]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hc2 : (c2 : ZMod 2) = M 0 0 + M 1 1 := by
        dsimp only [c2]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hc3 : (c3 : ZMod 2) = M 0 1 + M 1 0 := by
        dsimp only [c3]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hc0, hc1, hc2, hc3]
      exact (by decide : ∀ N : Matrix (Fin 2) (Fin 2) (ZMod 2),
        (N 1 1 + N 0 1 + N 1 0) • m0 + (N 0 1 + N 0 0 + N 1 1) • m1 +
          (N 0 0 + N 1 1) • m2 + (N 0 1 + N 1 0) • m3 = N) M
    · intro x
      set cx := coordO1Equiv.symm x
      have hker : toMat x = 0 ↔ ∀ k : Fin 4, (cx k : ZMod 2) = 0 := by
        dsimp only [toMat]
        constructor
        · intro h k
          have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦ M 0 0) h
          have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦ M 0 1) h
          have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦ M 1 0) h
          have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦ M 1 1) h
          simp [m0, m1, m2, m3] at h00 h01 h10 h11
          have h2z : (2 : ZMod 2) = 0 := by decide
          have hc2 : (cx 2 : ZMod 2) = 0 := by
            have : (cx 2 : ZMod 2) = (cx 0 + cx 2 + cx 3) + (cx 0 + cx 3) := by
              linear_combination -(cx 0 : ZMod 2) * h2z - (cx 3 : ZMod 2) * h2z
            rw [this, h00, h11, add_zero]
          have hc1 : (cx 1 : ZMod 2) = 0 := by
            have : (cx 1 : ZMod 2) = (cx 1 + cx 2) + cx 2 := by
              linear_combination -(cx 2 : ZMod 2) * h2z
            rw [this, h01, hc2, add_zero]
          have hc3 : (cx 3 : ZMod 2) = 0 := by
            have : (cx 3 : ZMod 2) = (cx 1 + cx 2 + cx 3) + (cx 1 + cx 2) := by
              linear_combination -(cx 1 : ZMod 2) * h2z - (cx 2 : ZMod 2) * h2z
            rw [this, h10, h01, add_zero]
          have hc0 : (cx 0 : ZMod 2) = 0 := by
            have : (cx 0 : ZMod 2) = (cx 0 + cx 3) + cx 3 := by
              linear_combination -(cx 3 : ZMod 2) * h2z
            rw [this, h11, hc3, add_zero]
          fin_cases k <;> assumption
        · intro h
          change (cx 0 : ZMod 2) • m0 + (cx 1 : ZMod 2) • m1 +
            (cx 2 : ZMod 2) • m2 + (cx 3 : ZMod 2) • m3 = 0
          simp only [h 0, h 1, h 2, h 3, zero_smul, add_zero]
      change toMat x = 0 ↔ ∃ y : O1, x = (2 : ℤ) • y
      rw [hker]
      constructor
      · intro h
        have hdvd : ∀ k, (2 : ℤ) ∣ cx k := fun k ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd (cx k) 2).mp (h k)
        refine ⟨coordO1Equiv (fun k ↦ cx k / 2), ?_⟩
        apply coordO1Equiv.symm.injective
        rw [map_zsmul, coordO1Equiv.symm_apply_apply]
        ext k
        exact (Int.mul_ediv_cancel' (hdvd k)).symm
      · rintro ⟨y, rfl⟩ k
        dsimp only [cx]
        rw [map_zsmul, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
        have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
        rw [h2, zero_mul]

private lemma exists_mat2_rep_O1_mod_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp11 : p ≠ 11) :
    ∃ ρ : O1 →+* Matrix (Fin 2) (Fin 2) (ZMod p),
      Function.Surjective ρ ∧
        ∀ x : O1, ρ x = 0 ↔ ∃ y : O1, x = (p : ℤ) • y := by
    obtain ⟨a, b, hab⟩ := exists_sq_add_sq_eq_neg_eleven hp2
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
      have hp_prime : Nat.Prime p := Fact.out
      rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hdvd with h1 | h2
      · exact hp_prime.ne_one h1
      · exact hp2 h2
    have h11_ne : (11 : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ 11 := (ZMod.natCast_eq_zero_iff 11 p).mp h
      have hp_prime : Nat.Prime p := Fact.out
      rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp hdvd with h1 | h11
      · exact hp_prime.ne_one h1
      · exact hp11 h11
    let inv2 : ZMod p := (2 : ZMod p)⁻¹
    let m0 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 0; 0, 1]
    let m1 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, -1; 1, 0]
    let mj : Matrix (Fin 2) (Fin 2) (ZMod p) := !![a, b; b, -a]
    let mk : Matrix (Fin 2) (Fin 2) (ZMod p) := !![-b, a; a, b]
    let m2 : Matrix (Fin 2) (Fin 2) (ZMod p) := inv2 • (m0 + mj)
    let m3 : Matrix (Fin 2) (Fin 2) (ZMod p) := inv2 • (m1 + mk)
    let toMat : O1 → Matrix (Fin 2) (Fin 2) (ZMod p) := fun x ↦
      let c := coordO1Equiv.symm x
      ((c 0 : ZMod p) + inv2 * (c 2 : ZMod p)) • m0 +
        ((c 1 : ZMod p) + inv2 * (c 3 : ZMod p)) • m1 +
        (inv2 * (c 2 : ZMod p)) • mj + (inv2 * (c 3 : ZMod p)) • mk
    have h2_inv : (2 : ZMod p) * inv2 = 1 := mul_inv_cancel₀ h2_ne
    have hinv2_2 : inv2 * (2 : ZMod p) = 1 := mul_comm (2 : ZMod p) inv2 ▸ h2_inv
    have h11_inv : (11 : ZMod p) * (11 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h11_ne
    have hm_11 : m1 * m1 = -m0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [m0, m1, Matrix.mul_apply, Fin.sum_univ_two]
    have hm_jj : mj * mj = (-11 : ZMod p) • m0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [m0, mj, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hab
      · ring
      · ring
      · linear_combination hab
    have hm_kk : mk * mk = (-11 : ZMod p) • m0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [m0, mk, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hab
      · ring
      · ring
      · linear_combination hab
    have hm_1j : m1 * mj = mk := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [m1, mj, mk, Matrix.mul_apply, Fin.sum_univ_two]
    have hm_j1 : mj * m1 = -mk := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [m1, mj, mk, Matrix.mul_apply, Fin.sum_univ_two]
    have hm_1k : m1 * mk = -mj := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [m1, mj, mk, Matrix.mul_apply, Fin.sum_univ_two]
    have hm_k1 : mk * m1 = mj := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [m1, mj, mk, Matrix.mul_apply, Fin.sum_univ_two]
    have hm_jk : mj * mk = (11 : ZMod p) • m1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [m1, mj, mk, Matrix.mul_apply, Fin.sum_univ_two]
      · ring
      · linear_combination hab
      · linear_combination -hab
      · ring
    have hm_kj : mk * mj = (-11 : ZMod p) • m1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [m1, mj, mk, Matrix.mul_apply, Fin.sum_univ_two]
      · ring
      · linear_combination -hab
      · linear_combination hab
      · ring
    have hm_0l : ∀ A, m0 * A = A := fun A ↦ by
      ext i j; fin_cases i <;> fin_cases j <;> simp [m0, Matrix.mul_apply, Fin.sum_univ_two]
    have hm_0r : ∀ A, A * m0 = A := fun A ↦ by
      ext i j; fin_cases i <;> fin_cases j <;> simp [m0, Matrix.mul_apply, Fin.sum_univ_two]
    have h_mul : ∀ x y : O1, toMat (x * y) = toMat x * toMat y := by
      intro x y
      set cx := coordO1Equiv.symm x
      set cy := coordO1Equiv.symm y
      have hx : x.1 = ofCoord basisO1 cx := congrArg Subtype.val (coordO1Equiv.apply_symm_apply x).symm
      have hy : y.1 = ofCoord basisO1 cy := congrArg Subtype.val (coordO1Equiv.apply_symm_apply y).symm
      have hxy : (x * y).1 = ofCoord basisO1 (mulO1 cx cy) := by
        change x.1 * y.1 = ofCoord basisO1 (mulO1 cx cy)
        rw [hx, hy, TauTrack.GrossZagier.ofCoord_mul_O1]
      have hcxy : coordO1Equiv.symm (x * y) = mulO1 cx cy := by
        apply coordO1Equiv.injective; apply Subtype.ext
        rw [congrArg Subtype.val (coordO1Equiv.apply_symm_apply (x * y)), hxy]; rfl
      dsimp only [toMat]
      rw [hcxy]
      have h_quat : ∀ x0 x1 x2 x3 y0 y1 y2 y3 : ZMod p,
          (x0 • m0 + x1 • m1 + x2 • mj + x3 • mk) * (y0 • m0 + y1 • m1 + y2 • mj + y3 • mk) =
            (x0 * y0 - x1 * y1 - 11 * x2 * y2 - 11 * x3 * y3) • m0 +
            (x0 * y1 + x1 * y0 + 11 * x2 * y3 - 11 * x3 * y2) • m1 +
            (x0 * y2 - x1 * y3 + x2 * y0 + x3 * y1) • mj +
            (x0 * y3 + x1 * y2 - x2 * y1 + x3 * y0) • mk := by
        intro x0 x1 x2 x3 y0 y1 y2 y3
        simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
          hm_0l, hm_0r, hm_11, hm_jj, hm_kk, hm_1j, hm_j1, hm_1k, hm_k1, hm_jk, hm_kj]
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
      rw [h_quat]
      have h_eq : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : ZMod p,
          a0 = b0 → a1 = b1 → a2 = b2 → a3 = b3 →
          a0 • m0 + a1 • m1 + a2 • mj + a3 • mk =
            b0 • m0 + b1 • m1 + b2 • mj + b3 • mk := by
        rintro a0 a1 a2 a3 b0 b1 b2 b3 rfl rfl rfl rfl; rfl
      apply h_eq <;>
        (simp only [mulO1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat];
         dsimp only [inv2]; field_simp [h2_ne]; ring)
    have h_one : toMat 1 = 1 := by
      have hc1 : coordO1Equiv.symm (⟨(1 : B11), O1.one_mem⟩ : O1) = ![1, 0, 0, 0] := by
        apply coordO1Equiv.injective; apply Subtype.ext
        rw [congrArg Subtype.val (coordO1Equiv.apply_symm_apply (⟨(1 : B11), O1.one_mem⟩ : O1))]
        change (1 : B11) = ofCoord basisO1 ![1, 0, 0, 0]
        ext <;> simp [TauTrack.GrossZagier.ofCoord_O1]
      have h1_eq : (1 : O1) = ⟨(1 : B11), O1.one_mem⟩ := rfl
      rw [h1_eq]
      dsimp only [toMat]
      rw [hc1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_one, Int.cast_zero, mul_zero, add_zero, zero_smul, one_smul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [m0]
    have h_add : ∀ x y : O1, toMat (x + y) = toMat x + toMat y := by
      intro x y
      simp only [toMat, map_add, Pi.add_apply, Int.cast_add, mul_add, add_smul]
      abel
    let ρ : O1 →+* Matrix (Fin 2) (Fin 2) (ZMod p) :=
      { toFun := toMat
        map_one' := h_one
        map_mul' := h_mul
        map_zero' := by dsimp only [toMat]; rw [map_zero]; simp
        map_add' := h_add }
    refine ⟨ρ, ?_, ?_⟩
    · intro M
      let x : ZMod p := inv2 * (M 0 0 + M 1 1)
      let y : ZMod p := inv2 * (M 1 0 - M 0 1)
      let s : ZMod p := inv2 * (M 0 0 - M 1 1)
      let t : ZMod p := inv2 * (M 0 1 + M 1 0)
      let u : ZMod p := -(11 : ZMod p)⁻¹ * (a * s + b * t)
      let v : ZMod p := -(11 : ZMod p)⁻¹ * (-b * s + a * t)
      let c0 : ℤ := (x - u).val
      let c1 : ℤ := (y - v).val
      let c2 : ℤ := (2 * u).val
      let c3 : ℤ := (2 * v).val
      refine ⟨coordO1Equiv ![c0, c1, c2, c3], ?_⟩
      change toMat (coordO1Equiv ![c0, c1, c2, c3]) = M
      dsimp only [toMat]
      rw [coordO1Equiv.symm_apply_apply]
      have hc0 : (c0 : ZMod p) = x - u := by
        dsimp only [c0]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hc1 : (c1 : ZMod p) = y - v := by
        dsimp only [c1]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hc2 : (c2 : ZMod p) = 2 * u := by
        dsimp only [c2]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hc3 : (c3 : ZMod p) = 2 * v := by
        dsimp only [c3]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hc0, hc1, hc2, hc3]
      have hu1 : inv2 * (2 * u) = u := by linear_combination u * hinv2_2
      have hv1 : inv2 * (2 * v) = v := by linear_combination v * hinv2_2
      rw [hu1, hv1]
      have h_ua : a * u - b * v = s := by
        dsimp only [u, v]
        calc a * (-(11 : ZMod p)⁻¹ * (a * s + b * t)) - b * (-(11 : ZMod p)⁻¹ * (-b * s + a * t))
            = -(11 : ZMod p)⁻¹ * (a ^ 2 + b ^ 2) * s := by ring
          _ = -(11 : ZMod p)⁻¹ * (-11) * s := by rw [hab]
          _ = ((11 : ZMod p) * (11 : ZMod p)⁻¹) * s := by ring
          _ = s := by rw [h11_inv, one_mul]
      have h_ub : a * v + b * u = t := by
        dsimp only [u, v]
        calc a * (-(11 : ZMod p)⁻¹ * (-b * s + a * t)) + b * (-(11 : ZMod p)⁻¹ * (a * s + b * t))
            = -(11 : ZMod p)⁻¹ * (a ^ 2 + b ^ 2) * t := by ring
          _ = -(11 : ZMod p)⁻¹ * (-11) * t := by rw [hab]
          _ = ((11 : ZMod p) * (11 : ZMod p)⁻¹) * t := by ring
          _ = t := by rw [h11_inv, one_mul]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, m0, m1, mj, mk,
          Matrix.of_apply]
      · calc (x - u + u) * 1 + (y - v + v) * 0 + u * a + v * (-b)
            = x + (a * u - b * v) := by ring
          _ = x + s := by rw [h_ua]
          _ = (inv2 * 2) * M 0 0 := by dsimp only [x, s]; ring
          _ = M 0 0 := by rw [hinv2_2, one_mul]
      · calc (x - u + u) * 0 + (y - v + v) * (-1) + u * b + v * a
            = -y + (a * v + b * u) := by ring
          _ = -y + t := by rw [h_ub]
          _ = (inv2 * 2) * M 0 1 := by dsimp only [y, t]; ring
          _ = M 0 1 := by rw [hinv2_2, one_mul]
      · calc (x - u + u) * 0 + (y - v + v) * 1 + u * b + v * a
            = y + (a * v + b * u) := by ring
          _ = y + t := by rw [h_ub]
          _ = (inv2 * 2) * M 1 0 := by dsimp only [y, t]; ring
          _ = M 1 0 := by rw [hinv2_2, one_mul]
      · calc (x - u + u) * 1 + (y - v + v) * 0 + u * (-a) + v * b
            = x - (a * u - b * v) := by ring
          _ = x - s := by rw [h_ua]
          _ = (inv2 * 2) * M 1 1 := by dsimp only [x, s]; ring
          _ = M 1 1 := by rw [hinv2_2, one_mul]
    · intro x
      set cx := coordO1Equiv.symm x
      have hker : toMat x = 0 ↔ ∀ k : Fin 4, (cx k : ZMod p) = 0 := by
        constructor
        · intro h k
          have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) ↦ M 0 0) h
          have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) ↦ M 0 1) h
          have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) ↦ M 1 0) h
          have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) ↦ M 1 1) h
          dsimp only [toMat] at h00 h01 h10 h11
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
            m0, m1, mj, mk, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01 h10 h11
          let x0 := (cx 0 : ZMod p) + inv2 * (cx 2 : ZMod p)
          let x1 := (cx 1 : ZMod p) + inv2 * (cx 3 : ZMod p)
          let x2 := inv2 * (cx 2 : ZMod p)
          let x3 := inv2 * (cx 3 : ZMod p)
          have hx0 : x0 = 0 := by
            have hsum : (2 : ZMod p) * x0 = 0 := by linear_combination h00 + h11
            exact (mul_eq_zero.mp hsum).resolve_left h2_ne
          have hx1 : x1 = 0 := by
            have hsum : (2 : ZMod p) * x1 = 0 := by linear_combination h10 - h01
            exact (mul_eq_zero.mp hsum).resolve_left h2_ne
          have hax : a * x2 - b * x3 = 0 := by
            have hsum : (2 : ZMod p) * (a * x2 - b * x3) = 0 := by
              linear_combination h00 - h11
            exact (mul_eq_zero.mp hsum).resolve_left h2_ne
          have hbx : b * x2 + a * x3 = 0 := by
            have hsum : (2 : ZMod p) * (b * x2 + a * x3) = 0 := by
              linear_combination h01 + h10
            exact (mul_eq_zero.mp hsum).resolve_left h2_ne
          have hx2 : x2 = 0 := by
            have h11x2 : (-11 : ZMod p) * x2 = 0 := by
              calc (-11 : ZMod p) * x2 = (a ^ 2 + b ^ 2) * x2 := by rw [hab]
                _ = a * (a * x2 - b * x3) + b * (b * x2 + a * x3) := by ring
                _ = 0 := by rw [hax, hbx]; ring
            exact (mul_eq_zero.mp h11x2).resolve_left (neg_ne_zero.mpr h11_ne)
          have hx3 : x3 = 0 := by
            have h11x3 : (-11 : ZMod p) * x3 = 0 := by
              calc (-11 : ZMod p) * x3 = (a ^ 2 + b ^ 2) * x3 := by rw [hab]
                _ = -b * (a * x2 - b * x3) + a * (b * x2 + a * x3) := by ring
                _ = 0 := by rw [hax, hbx]; ring
            exact (mul_eq_zero.mp h11x3).resolve_left (neg_ne_zero.mpr h11_ne)
          have hc2 : (cx 2 : ZMod p) = 0 := by
            calc (cx 2 : ZMod p) = (2 * inv2) * (cx 2 : ZMod p) := by rw [h2_inv, one_mul]
              _ = 2 * x2 := by dsimp only [x2]; ring
              _ = 0 := by rw [hx2, mul_zero]
          have hc3 : (cx 3 : ZMod p) = 0 := by
            calc (cx 3 : ZMod p) = (2 * inv2) * (cx 3 : ZMod p) := by rw [h2_inv, one_mul]
              _ = 2 * x3 := by dsimp only [x3]; ring
              _ = 0 := by rw [hx3, mul_zero]
          have hc0 : (cx 0 : ZMod p) = 0 := by
            have : (cx 0 : ZMod p) = x0 - x2 := by dsimp only [x0, x2]; ring
            rw [this, hx0, hx2, sub_zero]
          have hc1 : (cx 1 : ZMod p) = 0 := by
            have : (cx 1 : ZMod p) = x1 - x3 := by dsimp only [x1, x3]; ring
            rw [this, hx1, hx3, sub_zero]
          fin_cases k <;> assumption
        · intro h
          change ((cx 0 : ZMod p) + inv2 * (cx 2 : ZMod p)) • m0 +
            ((cx 1 : ZMod p) + inv2 * (cx 3 : ZMod p)) • m1 +
            (inv2 * (cx 2 : ZMod p)) • mj + (inv2 * (cx 3 : ZMod p)) • mk = 0
          simp only [h 0, h 1, h 2, h 3, mul_zero, add_zero, zero_smul]
      change toMat x = 0 ↔ ∃ y : O1, x = (p : ℤ) • y
      rw [hker]
      constructor
      · intro h
        have hdvd : ∀ k, (p : ℤ) ∣ cx k := fun k ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd (cx k) p).mp (h k)
        refine ⟨coordO1Equiv (fun k ↦ cx k / p), ?_⟩
        apply coordO1Equiv.symm.injective
        rw [map_zsmul, coordO1Equiv.symm_apply_apply]
        ext k
        exact (Int.mul_ediv_cancel' (hdvd k)).symm
      · rintro ⟨y, rfl⟩ k
        dsimp only [cx]
        rw [map_zsmul, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
        have hpz : ((p : ℤ) : ZMod p) = 0 := by simp
        rw [hpz, zero_mul]

private lemma exists_mat2_rep_O1_mod_p {p : ℕ} [Fact p.Prime] (hp11 : p ≠ 11) :
    ∃ ρ : O1 →+* Matrix (Fin 2) (Fin 2) (ZMod p),
      Function.Surjective ρ ∧
        ∀ x : O1, ρ x = 0 ↔ ∃ y : O1, x = (p : ℤ) • y := by
  by_cases hp2 : p = 2
  · subst hp2; exact exists_mat2_rep_O1_mod_2
  · exact exists_mat2_rep_O1_mod_odd hp2 hp11

private noncomputable def coordI12_11Equiv : (Fin 4 → ℤ) ≃+ I12_11 where
  toFun v := ⟨ofCoord basisI12_11 v, ⟨v, rfl⟩⟩
  invFun x := Classical.choose x.2
  left_inv v :=
    ofCoord_I12_11_injective
      (Classical.choose_spec (⟨v, rfl⟩ : ∃ w, ofCoord basisI12_11 w = ofCoord basisI12_11 v))
  right_inv x := Subtype.ext (Classical.choose_spec x.2)
  map_add' u v := by
    ext1
    change ofCoord basisI12_11 (u + v) = ofCoord basisI12_11 u + ofCoord basisI12_11 v
    ext <;> simp [ofCoord_I12_11] <;> ring

private def R11 (i : Bool) : AddSubgroup B11 := if i then I12_11 else O1.toAddSubgroup

private def O11 (i : Bool) : Subring B11 := if i then O2 else O1

private lemma R11_le_O1 (i : Bool) : R11 i ≤ O1.toAddSubgroup := by
  cases i
  · exact le_rfl
  · exact I12_11_le_O1

private lemma R11_mul_left_O1 (i : Bool) {r x : B11} (hr : r ∈ O1) (hx : x ∈ R11 i) :
    r * x ∈ R11 i := by
  cases i
  · exact O1.mul_mem hr hx
  · exact O1_mul_mem_I12_11 hr hx

private lemma mul_mem_R11_iff (i : Bool) (y : B11) :
    (∀ a ∈ R11 i, a * y ∈ R11 i) ↔ y ∈ O11 i := by
  cases i
  · constructor
    · intro h; simpa [R11, O11] using h 1 O1.one_mem
    · intro hy a ha; exact O1.mul_mem ha hy
  · exact mul_mem_I12_11_iff_mem_O2 y

private noncomputable def coordR11Equiv (i : Bool) : (Fin 4 → ℤ) ≃+ R11 i :=
  match i with
  | false => coordO1Equiv
  | true => coordI12_11Equiv

private def idealProd11 {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    (L : AddSubgroup B11) (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : AddSubgroup B11 :=
  AddSubgroup.closure { w : B11 | ∃ z ∈ L, ∃ α ∈ 𝔞, w = z * φ (α : _) }

private lemma idealProd11_le {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    {L : AddSubgroup B11} (hLK : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L, z * φ (α : _) ∈ L)
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : idealProd11 φ L 𝔞 ≤ L := by
  rw [idealProd11, AddSubgroup.closure_le]
  rintro _ ⟨z, hz, α, _, rfl⟩
  exact hLK α z hz

private lemma idealProd11_mul_left {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    {L : AddSubgroup B11} (hLO : ∀ r ∈ O1, ∀ z ∈ L, r * z ∈ L)
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    ∀ r ∈ O1, ∀ w ∈ idealProd11 φ L 𝔞, r * w ∈ idealProd11 φ L 𝔞 := by
  intro r hr w hw
  induction hw using AddSubgroup.closure_induction with
  | mem _ h =>
    rcases h with ⟨z, hz, α, hα, rfl⟩
    exact AddSubgroup.subset_closure ⟨r * z, hLO r hr z hz, α, hα, by rw [mul_assoc]⟩
  | zero => rw [mul_zero]; exact AddSubgroup.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact AddSubgroup.add_mem _ hx hy
  | neg x _ hx => rw [mul_neg]; exact AddSubgroup.neg_mem _ hx

private lemma idealProd11_mul_K {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    (L : AddSubgroup B11) (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    ∀ β : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ w ∈ idealProd11 φ L 𝔞,
      w * φ (β : _) ∈ idealProd11 φ L 𝔞 := by
  intro β w hw
  induction hw using AddSubgroup.closure_induction with
  | mem _ h =>
    rcases h with ⟨z, hz, α, hα, rfl⟩
    refine AddSubgroup.subset_closure ⟨z, hz, α * β, 𝔞.mul_mem_right β hα, ?_⟩
    rw [mul_assoc, ← map_mul]
    rfl
  | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact AddSubgroup.add_mem _ hx hy
  | neg x _ hx => rw [neg_mul]; exact AddSubgroup.neg_mem _ hx

private lemma idealProd11_top {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    {L : AddSubgroup B11} (hLK : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L, z * φ (α : _) ∈ L) :
    idealProd11 φ L ⊤ = L := by
  refine le_antisymm (idealProd11_le φ hLK ⊤) (fun z hz ↦ ?_)
  exact AddSubgroup.subset_closure ⟨z, hz, 1, Submodule.mem_top, by simp⟩

private lemma idealProd11_mul_ideal {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    (L : AddSubgroup B11) (𝔞 𝔟 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    idealProd11 φ (idealProd11 φ L 𝔞) 𝔟 = idealProd11 φ L (𝔞 * 𝔟) := by
  refine le_antisymm ?_ ?_
  · rw [idealProd11, AddSubgroup.closure_le]
    rintro _ ⟨w, hw, β, hβ, rfl⟩
    induction hw using AddSubgroup.closure_induction with
    | mem _ h =>
      rcases h with ⟨z, hz, α, hα, rfl⟩
      refine AddSubgroup.subset_closure ⟨z, hz, α * β, Ideal.mul_mem_mul hα hβ, ?_⟩
      rw [mul_assoc, ← map_mul]; rfl
    | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact AddSubgroup.add_mem _ hx hy
    | neg x _ hx => rw [neg_mul]; exact AddSubgroup.neg_mem _ hx
  · rw [idealProd11, AddSubgroup.closure_le]
    rintro _ ⟨z, hz, γ, hγ, rfl⟩
    refine Submodule.mul_induction_on hγ (fun α hα β hβ ↦ ?_) (fun x y hx hy ↦ ?_)
    · refine AddSubgroup.subset_closure
        ⟨z * φ (α : _), AddSubgroup.subset_closure ⟨z, hz, α, hα, rfl⟩, β, hβ, ?_⟩
      rw [mul_assoc, ← map_mul]; rfl
    · change z * φ ((x : _) + (y : _)) ∈ _
      rw [map_add, mul_add]
      exact AddSubgroup.add_mem _ hx hy

private lemma relIndex_pos_of_ne_bot_11 (i : Bool) {L : AddSubgroup B11} (hL_le : L ≤ R11 i)
    (hL_mul : ∀ r ∈ O1, ∀ z ∈ L, r * z ∈ L) (hL_ne : L ≠ ⊥) :
    0 < L.relIndex (R11 i) := by
  have hne : ∃ z ∈ L, z ≠ 0 := by
    by_contra h
    push Not at h
    apply hL_ne
    ext z; simp only [AddSubgroup.mem_bot]
    exact ⟨fun hz ↦ h z hz, fun hz ↦ hz ▸ L.zero_mem⟩
  obtain ⟨z, hzL, hz0⟩ := hne
  have hzO1 : z ∈ O1 := R11_le_O1 i (hL_le hzL)
  obtain ⟨vz, hvz⟩ := hzO1
  have hstar_O1 : star z ∈ O1 := by
    refine ⟨![vz 0 + vz 2, -vz 1, -vz 2, -vz 3], ?_⟩
    rw [← hvz]; ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring
  have hnrd_pos : 0 < nrd z := nrd_pos_B11 hz0
  have hnrd_int : ∃ m : ℤ, (m : ℚ) = nrd z ∧ 0 < m := by
    refine ⟨(vz 0 ^ 2 + vz 0 * vz 2 + 3 * vz 2 ^ 2 + vz 1 ^ 2 + vz 1 * vz 3 + 3 * vz 3 ^ 2), ?_, ?_⟩
    · rw [← hvz]; simp [nrd, TauTrack.GrossZagier.ofCoord_O1]; ring
    · have hq : ((vz 0 ^ 2 + vz 0 * vz 2 + 3 * vz 2 ^ 2 + vz 1 ^ 2 + vz 1 * vz 3 + 3 * vz 3 ^ 2 : ℤ) : ℚ) = nrd z := by
        rw [← hvz]; simp [nrd, TauTrack.GrossZagier.ofCoord_O1]; ring
      exact_mod_cast hq.symm ▸ hnrd_pos
  obtain ⟨m, hm, hm0⟩ := hnrd_int
  have hm_mem : ((m : ℚ) : B11) ∈ L := by
    have hmul : star z * z = ⟨nrd z, 0, 0, 0⟩ := by
      ext <;> simp [nrd] <;> ring
    rw [hm]
    change (⟨nrd z, 0, 0, 0⟩ : B11) ∈ L
    rw [← hmul]
    exact hL_mul (star z) hstar_O1 z hzL
  have hm_R11 : ∀ x ∈ R11 i, (m : ℤ) • x ∈ L := by
    intro x hx
    have hxO1 : x ∈ O1 := R11_le_O1 i hx
    have heq : (m : ℤ) • x = x * ((m : ℚ) : B11) := by
      ext <;> simp <;> ring
    rw [heq]
    exact hL_mul x hxO1 _ hm_mem
  have hm_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm0.ne'
  have : NeZero m.natAbs := ⟨hm_pos.ne'⟩
  let f : (Fin 4 → ZMod m.natAbs) → (R11 i ⧸ L.addSubgroupOf (R11 i)) := fun v ↦
    QuotientAddGroup.mk (coordR11Equiv i (fun k ↦ ((v k).val : ℤ)))
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    let c := (coordR11Equiv i).symm x
    refine ⟨fun k ↦ (c k : ZMod m.natAbs), ?_⟩
    dsimp only [f]
    rw [QuotientAddGroup.eq]
    have hdiff : ∃ y : R11 i, -coordR11Equiv i (fun k ↦ (((c k : ZMod m.natAbs).val : ℤ))) + x = m • y := by
      have hdvd : ∀ k : Fin 4, m ∣ (c k - ((c k : ZMod m.natAbs).val : ℤ)) := by
        intro k
        rw [← Int.natAbs_of_nonneg hm0.le, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp
      refine ⟨coordR11Equiv i (fun k ↦ (c k - ((c k : ZMod m.natAbs).val : ℤ)) / m), ?_⟩
      apply (coordR11Equiv i).symm.injective
      rw [map_add, map_neg, map_zsmul, (coordR11Equiv i).symm_apply_apply,
        (coordR11Equiv i).symm_apply_apply]
      ext k
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      linarith [Int.mul_ediv_cancel' (hdvd k)]
    obtain ⟨y, hy⟩ := hdiff
    change (-coordR11Equiv i (fun k ↦ (((c k : ZMod m.natAbs).val : ℤ))) + x : R11 i).1 ∈ L
    rw [hy]
    exact hm_R11 y.1 y.2
  have : Finite (R11 i ⧸ L.addSubgroupOf (R11 i)) := Finite.of_surjective f hf
  exact Nat.pos_of_ne_zero (@AddSubgroup.index_ne_zero_of_finite _ _ _ this)

private lemma algHom_mem_O11 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (i : Bool)
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11) (hφ : φ (omegaD D) ∈ O11 i)
    (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : φ (α : _) ∈ O11 i := by
  obtain ⟨m, n, hmn⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund α.1).mp α.2
  change φ α.1 ∈ O11 i
  rw [hmn, map_add, map_mul, map_intCast, map_intCast]
  exact (O11 i).add_mem (intCast_mem (O11 i) m) ((O11 i).mul_mem (intCast_mem (O11 i) n) hφ)

private lemma mat2_submodule_finrank {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (act : Matrix (Fin 2) (Fin 2) (ZMod p) →+* Module.End (ZMod p) V)
    (U : Submodule (ZMod p) V) (hU : ∀ M, ∀ u ∈ U, act M u ∈ U) :
    Module.finrank (ZMod p) U =
      2 * Module.finrank (ZMod p) (U.map (act !![(1 : ZMod p), 0; 0, 0])) := by
  let e11 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 0; 0, 0]
  let e22 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 0; 0, 1]
  let e12 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 1; 0, 0]
  let e21 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 0; 1, 0]
  have he_sum : e11 + e22 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e11, e22]
  have he11_22 : e11 * e22 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e11, e22, Matrix.mul_apply, Fin.sum_univ_two]
  have he12_21 : e12 * e21 = e11 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e11, e12, e21, Matrix.mul_apply, Fin.sum_univ_two]
  have he21_12 : e21 * e12 = e22 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e22, e12, e21, Matrix.mul_apply, Fin.sum_univ_two]
  have he21_11 : e21 * e11 = e21 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e11, e21, Matrix.mul_apply, Fin.sum_univ_two]
  have he12_22 : e12 * e22 = e12 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e22, e12, Matrix.mul_apply, Fin.sum_univ_two]
  let U11 := U.map (act e11)
  let U22 := U.map (act e22)
  have hsup : U = U11 ⊔ U22 := by
    apply le_antisymm
    · intro u hu
      have hu1 : act e11 u ∈ U11 := Submodule.mem_map_of_mem hu
      have hu2 : act e22 u ∈ U22 := Submodule.mem_map_of_mem hu
      have hsum : u = act e11 u + act e22 u := by
        calc u = act 1 u := by rw [map_one]; rfl
          _ = act (e11 + e22) u := by rw [he_sum]
          _ = act e11 u + act e22 u := by rw [map_add]; rfl
      rw [hsum]
      exact Submodule.add_mem_sup hu1 hu2
    · refine sup_le (Submodule.map_le_iff_le_comap.mpr fun u hu ↦ hU e11 u hu)
        (Submodule.map_le_iff_le_comap.mpr fun u hu ↦ hU e22 u hu)
  have hdisj : Disjoint U11 U22 := by
    rw [disjoint_iff]
    apply eq_bot_iff.mpr
    rintro v ⟨⟨u1, _, rfl⟩, ⟨u2, _, hu2⟩⟩
    have h1 : act e11 (act e11 u1) = act e11 u1 := by
      rw [← mul_apply_eq_comp, ← map_mul act]
      have he11 : e11 * e11 = e11 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [e11, Matrix.mul_apply, Fin.sum_univ_two]
      rw [he11]
    have h2 : act e11 (act e22 u2) = 0 := by
      rw [← mul_apply_eq_comp, ← map_mul act, he11_22, map_zero]; rfl
    rw [← h1, ← hu2, h2]
    exact Submodule.zero_mem _
  have hdim_eq : Module.finrank (ZMod p) U22 = Module.finrank (ZMod p) U11 := by
    let f12 : U11 →ₗ[ZMod p] U22 :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨act e21 v, by
          rcases hv with ⟨u, hu, rfl⟩
          refine ⟨act e21 u, hU e21 u hu, ?_⟩
          rw [← mul_apply_eq_comp, ← map_mul act, ← mul_apply_eq_comp, ← map_mul act,
            he21_11, show e22 * e21 = e21 by
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [e22, e21, Matrix.mul_apply, Fin.sum_univ_two]]⟩
        map_add' := fun a b ↦ by ext1; simp
        map_smul' := fun c a ↦ by ext1; simp }
    let f21 : U22 →ₗ[ZMod p] U11 :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨act e12 v, by
          rcases hv with ⟨u, hu, rfl⟩
          refine ⟨act e12 u, hU e12 u hu, ?_⟩
          rw [← mul_apply_eq_comp, ← map_mul act, ← mul_apply_eq_comp, ← map_mul act,
            he12_22, show e11 * e12 = e12 by
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [e11, e12, Matrix.mul_apply, Fin.sum_univ_two]]⟩
        map_add' := fun a b ↦ by ext1; simp
        map_smul' := fun c a ↦ by ext1; simp }
    let e : U11 ≃ₗ[ZMod p] U22 :=
      LinearEquiv.ofLinearMap f12 f21
        (LinearMap.ext fun ⟨v, hv⟩ ↦ by
          ext1; rcases hv with ⟨u, _, rfl⟩
          dsimp [f12, f21]
          rw [← mul_apply_eq_comp, ← map_mul act, ← mul_apply_eq_comp, ← map_mul act,
            he21_12, show e22 * e22 = e22 by
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [e22, Matrix.mul_apply, Fin.sum_univ_two]])
        (LinearMap.ext fun ⟨v, hv⟩ ↦ by
          ext1; rcases hv with ⟨u, _, rfl⟩
          dsimp [f12, f21]
          rw [← mul_apply_eq_comp, ← map_mul act, ← mul_apply_eq_comp, ← map_mul act,
            he12_21, show e11 * e11 = e11 by
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [e11, Matrix.mul_apply, Fin.sum_univ_two]])
    exact e.symm.finrank_eq
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq U11 U22
  rw [← hsup, hdisj.eq_bot, finrank_bot, add_zero, hdim_eq] at hadd
  change Module.finrank (ZMod p) U = 2 * Module.finrank (ZMod p) U11
  omega

private lemma isIntegral_O11 (i : Bool) {y : B11} (hy : y ∈ O11 i) : IsIntegral ℤ y := by
  have hO1 : ∀ z ∈ O1, IsIntegral ℤ z := by
    rintro z ⟨v, rfl⟩
    let tr_z : ℤ := 2 * v 0 + v 2
    let nr_z : ℤ := v 0 ^ 2 + v 0 * v 2 + 3 * v 2 ^ 2 + v 1 ^ 2 + v 1 * v 3 + 3 * v 3 ^ 2
    refine ⟨Polynomial.X ^ 2 - (Polynomial.C tr_z * Polynomial.X - Polynomial.C nr_z), ?_, ?_⟩
    · have hdeg : (Polynomial.C tr_z * Polynomial.X - Polynomial.C nr_z).degree ≤ 1 := by
        compute_degree!
      exact Polynomial.monic_X_pow_sub (lt_of_le_of_lt hdeg (by decide))
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul_X,
        Polynomial.eval₂_C]
      have hre2 : 2 * (ofCoord basisO1 v).re = tr_z := by
        simp [TauTrack.GrossZagier.ofCoord_O1, tr_z]; ring
      have hnr2 : nrd (ofCoord basisO1 v) = nr_z := by
        simp [nrd, TauTrack.GrossZagier.ofCoord_O1, nr_z]; ring
      have hsq : ofCoord basisO1 v ^ 2 =
          ((2 * (ofCoord basisO1 v).re) • ofCoord basisO1 v) -
            ((nrd (ofCoord basisO1 v) : ℚ) : B11) := by
        rw [sq, mul_self_eq]
      rw [hsq, hre2, hnr2]
      ext <;> simp
  have hO2 : ∀ z ∈ O2, IsIntegral ℤ z := by
    rintro z ⟨v, rfl⟩
    let tr_z : ℤ := 2 * v 0 - v 1 - v 2
    let nr_z : ℤ := v 0 ^ 2 - v 0 * v 1 - v 0 * v 2 + v 1 ^ 2 + v 1 * v 2 + v 1 * v 3 +
      4 * v 2 ^ 2 + 4 * v 2 * v 3 + 4 * v 3 ^ 2
    refine ⟨Polynomial.X ^ 2 - (Polynomial.C tr_z * Polynomial.X - Polynomial.C nr_z), ?_, ?_⟩
    · have hdeg : (Polynomial.C tr_z * Polynomial.X - Polynomial.C nr_z).degree ≤ 1 := by
        compute_degree!
      exact Polynomial.monic_X_pow_sub (lt_of_le_of_lt hdeg (by decide))
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul_X,
        Polynomial.eval₂_C]
      have hre2 : 2 * (ofCoord basisO2 v).re = tr_z := by
        simp [TauTrack.GrossZagier.ofCoord_O2, tr_z]; ring
      have hnr2 : nrd (ofCoord basisO2 v) = nr_z := by
        simp [nrd, TauTrack.GrossZagier.ofCoord_O2, nr_z]; ring
      have hsq : ofCoord basisO2 v ^ 2 =
          ((2 * (ofCoord basisO2 v).re) • ofCoord basisO2 v) -
            ((nrd (ofCoord basisO2 v) : ℚ) : B11) := by
        rw [sq, mul_self_eq]
      rw [hsq, hre2, hnr2]
      ext <;> simp
  cases i
  · exact hO1 y hy
  · exact hO2 y hy

private lemma exists_prime_ideal_dvd_11_case2 {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (i₁ : Bool) (φ₁ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    (hφ₁ : φ₁ (omegaD D) ∈ O11 i₁)
    {L₂ : AddSubgroup B11} (hL₂_le : L₂ ≤ R11 i₁)
    (hL₂_K : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L₂, z * φ₁ (α : _) ∈ L₂)
    {p : ℕ} [Fact p.Prime] (π : R11 i₁ →+ (Fin 4 → ZMod p))
    (hπ_surj : Function.Surjective π)
    (hπ_ker : ∀ x : R11 i₁, π x = 0 ↔ ∃ y : R11 i₁, x = (p : ℤ) • y)
    (hπ_smul : ∀ (c : ZMod p) (x : R11 i₁), c • π x = π ((c.val : ℤ) • x))
    (W : Submodule (ZMod p) (Fin 4 → ZMod p))
    (hW_def : ∀ v, v ∈ W ↔ ∃ x : R11 i₁, x.1 ∈ L₂ ∧ π x = v)
    (ρ : O1 →+* Matrix (Fin 2) (Fin 2) (ZMod p))
    (hρ_surj : Function.Surjective ρ)
    (matAct : Matrix (Fin 2) (Fin 2) (ZMod p) →+* Module.End (ZMod p) (Fin 4 → ZMod p))
    (hmatAct_eq : ∀ (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (r : O1), ρ r = M → ∀ x : R11 i₁,
      matAct M (π x) = π ⟨r.1 * x.1, R11_mul_left_O1 i₁ r.2 x.2⟩)
    (hW_inv : ∀ M, ∀ v ∈ W, matAct M v ∈ W)
    (hW2 : Module.finrank (ZMod p) W = 2) :
    ∃ 𝔭 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
      𝔭 ≠ ⊥ ∧ 𝔭 ≠ ⊤ ∧ ((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 ∧
        L₂ ≤ idealProd11 φ₁ (R11 i₁) 𝔭 := by
  have hp_prime : Nat.Prime p := Fact.out
  let e11 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 0; 0, 0]
  have htop_dim : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Fin 4 → ZMod p)) = 4 := by
    simp
  let S := (Fin 4 → ZMod p) ⧸ W
  have hS_dim : Module.finrank (ZMod p) S = 2 := by
    have hq := Submodule.finrank_quotient_add_finrank W
    simp only [Module.finrank_pi, Fintype.card_fin, hW2] at hq
    dsimp only [S]
    omega
  let sAct : Matrix (Fin 2) (Fin 2) (ZMod p) →+* Module.End (ZMod p) S :=
    { toFun := fun M ↦ W.mapQ W (matAct M) (fun v hv ↦ hW_inv M v hv)
      map_one' := by
        apply LinearMap.ext; intro s; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W s
        simp
      map_mul' := fun M₁ M₂ ↦ by
        apply LinearMap.ext; intro s; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W s
        simp
      map_zero' := by
        apply LinearMap.ext; intro s; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W s
        simp
      map_add' := fun M₁ M₂ ↦ by
        apply LinearMap.ext; intro s; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W s
        simp }
  let S11 : Submodule (ZMod p) S := (⊤ : Submodule (ZMod p) S).map (sAct e11)
  have hS11_dim : Module.finrank (ZMod p) S11 = 1 := by
    have h := mat2_submodule_finrank sAct ⊤ (fun _ _ _ ↦ Submodule.mem_top)
    rw [finrank_top, hS_dim] at h
    dsimp only [S11, e11]
    omega
  have hS11_ne : S11 ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hS11_dim
    omega
  obtain ⟨s₀, hs₀_mem, hs₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS11_ne
  have hS11_span : ∀ s ∈ S11, ∃ c : ZMod p, s = c • s₀ := by
    intro s hs
    have hspan : Submodule.span (ZMod p) {s₀} = S11 := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hs₀_mem)
      · rw [finrank_span_singleton hs₀_ne, hS11_dim]
    rw [← hspan, Submodule.mem_span_singleton] at hs
    rcases hs with ⟨c, rfl⟩
    exact ⟨c, rfl⟩
  let R_mul (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) (x : R11 i₁) : R11 i₁ :=
    ⟨x.1 * φ₁ (α : _), (mul_mem_R11_iff i₁ _).mpr (algHom_mem_O11 hD_neg hD_fund i₁ φ₁ hφ₁ α) x.1 x.2⟩
  let R_fun (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) (v : Fin 4 → ZMod p) : Fin 4 → ZMod p :=
    π (R_mul α (Classical.choose (hπ_surj v)))
  have hR_eq : ∀ (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) (x : R11 i₁),
      R_fun α (π x) = π (R_mul α x) := by
    intro α x
    dsimp only [R_fun]
    set x₀ := Classical.choose (hπ_surj (π x))
    have hx₀ : π x₀ = π x := Classical.choose_spec (hπ_surj (π x))
    obtain ⟨x', hx'⟩ := (hπ_ker (x₀ - x)).mp (by rw [map_sub, hx₀, sub_self])
    apply sub_eq_zero.mp
    rw [← map_sub]
    have hdiff : R_mul α x₀ - R_mul α x = (p : ℤ) • R_mul α x' := by
      ext1
      have hx'1 : x₀.1 - x.1 = (p : ℤ) • x'.1 := congrArg Subtype.val hx'
      change x₀.1 * φ₁ (α : _) - x.1 * φ₁ (α : _) = (p : ℤ) • (x'.1 * φ₁ (α : _))
      rw [← sub_mul, hx'1, smul_mul_assoc]
    rw [hdiff]
    exact (hπ_ker _).mpr ⟨_, rfl⟩
  let R_lin (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
      (Fin 4 → ZMod p) →ₗ[ZMod p] (Fin 4 → ZMod p) :=
    { toFun := R_fun α
      map_add' := fun u v ↦ by
        obtain ⟨x, rfl⟩ := hπ_surj u
        obtain ⟨y, rfl⟩ := hπ_surj v
        rw [← map_add, hR_eq, hR_eq, hR_eq, ← map_add]
        congr 1; ext1; exact add_mul x.1 y.1 _
      map_smul' := fun c u ↦ by
        obtain ⟨x, rfl⟩ := hπ_surj u
        rw [RingHom.id_apply, hπ_smul, hR_eq, hR_eq]
        have heq : R_mul α ((c.val : ℤ) • x) = (c.val : ℤ) • R_mul α x := by
          ext1; change ((c.val : ℤ) • x.1) * φ₁ (α : _) = (c.val : ℤ) • (x.1 * φ₁ (α : _))
          rw [smul_mul_assoc]
        rw [heq, ← hπ_smul] }
  have hR_W : ∀ α, ∀ v ∈ W, R_lin α v ∈ W := by
    intro α v hv
    obtain ⟨x, hxL, rfl⟩ := (hW_def v).mp hv
    change R_fun α (π x) ∈ W
    rw [hR_eq]
    exact (hW_def _).mpr ⟨_, hL₂_K α x.1 hxL, rfl⟩
  have hR_comm : ∀ α M v, R_lin α (matAct M v) = matAct M (R_lin α v) := by
    intro α M v
    obtain ⟨x, rfl⟩ := hπ_surj v
    obtain ⟨r, hr⟩ := hρ_surj M
    change R_fun α (matAct M (π x)) = matAct M (R_fun α (π x))
    rw [hmatAct_eq M r hr x, hR_eq α _, hR_eq α x, hmatAct_eq M r hr _]
    congr 1; ext1; exact mul_assoc r.1 x.1 _
  let R_quot (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : S →ₗ[ZMod p] S :=
    W.mapQ W (R_lin α) (hR_W α)
  have hRq_comm : ∀ α M s, R_quot α (sAct M s) = sAct M (R_quot α s) := by
    intro α M s
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W s
    simp only [R_quot, sAct, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    erw [Submodule.mapQ_apply, Submodule.mapQ_apply]
    rw [hR_comm]
  have hRq_S11 : ∀ α, R_quot α s₀ ∈ S11 := by
    intro α
    rcases hs₀_mem with ⟨s, _, rfl⟩
    refine ⟨R_quot α s, Submodule.mem_top, ?_⟩
    exact (hRq_comm α e11 s).symm
  let ψ_fun (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : ZMod p :=
    Classical.choose (hS11_span (R_quot α s₀) (hRq_S11 α))
  have hψ_s0 : ∀ α, R_quot α s₀ = ψ_fun α • s₀ := fun α ↦
    Classical.choose_spec (hS11_span (R_quot α s₀) (hRq_S11 α))
  have hRq_all : ∀ α (s : S), R_quot α s = ψ_fun α • s := by
    intro α s
    let e22 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 0; 0, 1]
    let e12 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 1; 0, 0]
    let e21 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 0; 1, 0]
    have he_sum : e11 + e22 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [e11, e22]
    have he21_12 : e21 * e12 = e22 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [e22, e12, e21, Matrix.mul_apply, Fin.sum_univ_two]
    have hs1 : sAct e11 s ∈ S11 := ⟨s, Submodule.mem_top, rfl⟩
    have hs2 : sAct e12 s ∈ S11 := by
      refine ⟨sAct e12 s, Submodule.mem_top, ?_⟩
      rw [← mul_apply_eq_comp, ← map_mul sAct]
      have he11_12 : e11 * e12 = e12 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [e11, e12, Matrix.mul_apply, Fin.sum_univ_two]
      rw [he11_12]
    obtain ⟨c₁, hc₁⟩ := hS11_span _ hs1
    obtain ⟨c₂, hc₂⟩ := hS11_span _ hs2
    have hs_eq : s = c₁ • s₀ + c₂ • sAct e21 s₀ := by
      calc s = sAct 1 s := by rw [map_one]; rfl
        _ = sAct (e11 + e22) s := by rw [he_sum]
        _ = sAct e11 s + sAct (e21 * e12) s := by rw [map_add, he21_12]; rfl
        _ = c₁ • s₀ + sAct e21 (c₂ • s₀) := by rw [hc₁, map_mul]; simp [hc₂]
        _ = c₁ • s₀ + c₂ • sAct e21 s₀ := by rw [map_smul]
    conv_lhs => rw [hs_eq]
    rw [map_add, map_smul, map_smul, hψ_s0, hRq_comm, hψ_s0, map_smul]
    conv_rhs => rw [hs_eq]
    rw [smul_add, smul_comm c₁ (ψ_fun α), smul_comm c₂ (ψ_fun α)]
  let ψ : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) →+* ZMod p :=
    { toFun := ψ_fun
      map_one' := by
        have h1 : R_quot 1 s₀ = s₀ := by
          obtain ⟨v, hv⟩ := Submodule.mkQ_surjective W s₀
          rw [← hv]; simp only [R_quot]; erw [Submodule.mapQ_apply]
          congr 1; obtain ⟨x, rfl⟩ := hπ_surj v
          change R_fun 1 (π x) = π x; rw [hR_eq]
          congr 1; ext1; change x.1 * φ₁ 1 = x.1; rw [map_one, mul_one]
        have h2 : (ψ_fun 1 - 1) • s₀ = 0 := by
          rw [sub_smul, one_smul, ← hψ_s0, h1, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hs₀_ne)
      map_mul' := fun α β ↦ by
        have hmul : R_quot (α * β) s₀ = R_quot β (R_quot α s₀) := by
          obtain ⟨v, hv⟩ := Submodule.mkQ_surjective W s₀
          rw [← hv]; simp only [R_quot]; erw [Submodule.mapQ_apply, Submodule.mapQ_apply]
          congr 1; obtain ⟨x, rfl⟩ := hπ_surj v
          change R_fun (α * β) (π x) = R_fun β (R_fun α (π x))
          rw [hR_eq (α * β), hR_eq α, hR_eq β]
          congr 1; ext1
          change x.1 * φ₁ ((α : _) * (β : _)) = (x.1 * φ₁ (α : _)) * φ₁ (β : _)
          rw [map_mul, mul_assoc]
        have h2 : (ψ_fun (α * β) - ψ_fun α * ψ_fun β) • s₀ = 0 := by
          rw [sub_smul, ← hψ_s0, hmul, hψ_s0, map_smul, hψ_s0, smul_smul, mul_comm (ψ_fun α), sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hs₀_ne)
      map_zero' := by
        have h0 : R_quot 0 s₀ = 0 := by
          obtain ⟨v, hv⟩ := Submodule.mkQ_surjective W s₀
          rw [← hv]; simp only [R_quot]; erw [Submodule.mapQ_apply]
          rw [← map_zero W.mkQ]; congr 1
          obtain ⟨x, rfl⟩ := hπ_surj v
          change R_fun 0 (π x) = 0; rw [hR_eq]
          have : R_mul 0 x = 0 := by ext1; change x.1 * φ₁ 0 = 0; rw [map_zero, mul_zero]
          rw [this, map_zero]
        have h2 : ψ_fun 0 • s₀ = 0 := by rw [← hψ_s0, h0]
        exact (smul_eq_zero.mp h2).resolve_right hs₀_ne
      map_add' := fun α β ↦ by
        have hadd : R_quot (α + β) s₀ = R_quot α s₀ + R_quot β s₀ := by
          obtain ⟨v, hv⟩ := Submodule.mkQ_surjective W s₀
          rw [← hv]; simp only [R_quot]
          erw [Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.mapQ_apply]
          rw [← Submodule.Quotient.mk_add]; congr 1; obtain ⟨x, rfl⟩ := hπ_surj v
          change R_fun (α + β) (π x) = R_fun α (π x) + R_fun β (π x)
          rw [hR_eq, hR_eq, hR_eq, ← map_add]
          congr 1; ext1
          change x.1 * φ₁ ((α : _) + (β : _)) = x.1 * φ₁ (α : _) + x.1 * φ₁ (β : _)
          rw [map_add, mul_add]
        have h2 : (ψ_fun (α + β) - (ψ_fun α + ψ_fun β)) • s₀ = 0 := by
          rw [sub_smul, add_smul, ← hψ_s0, ← hψ_s0, ← hψ_s0, hadd, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hs₀_ne) }
  let 𝔭 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) := RingHom.ker ψ
  have h𝔭_ne_top : 𝔭 ≠ ⊤ := by
    intro htop
    have h1 : (1 : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := htop ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  have h𝔭_ne_bot : 𝔭 ≠ ⊥ := by
    intro hbot
    have hp_mem : ((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
      rw [RingHom.mem_ker, map_intCast]; simp
    rw [hbot, Ideal.mem_bot] at hp_mem
    have hp0 : ((p : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) = 0 := congrArg Subtype.val hp_mem
    have hre := congrArg QuadraticAlgebra.re hp0
    simp at hre
    exact hp_prime.ne_zero hre
  let L_ideal := idealProd11 φ₁ (R11 i₁) 𝔭
  have hL_ideal_le : L_ideal ≤ R11 i₁ := idealProd11_le φ₁
    (fun α z hz ↦ (mul_mem_R11_iff i₁ _).mpr (algHom_mem_O11 hD_neg hD_fund i₁ φ₁ hφ₁ α) z hz) 𝔭
  let W_ideal : Submodule (ZMod p) (Fin 4 → ZMod p) :=
    { carrier := { v | ∃ x : R11 i₁, x.1 ∈ L_ideal ∧ π x = v }
      zero_mem' := ⟨0, L_ideal.zero_mem, map_zero π⟩
      add_mem' := by
        rintro _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
        exact ⟨x₁ + x₂, L_ideal.add_mem hx₁ hx₂, map_add π x₁ x₂⟩
      smul_mem' := by
        rintro c _ ⟨x, hx, rfl⟩
        refine ⟨(c.val : ℤ) • x, L_ideal.zsmul_mem hx _, ?_⟩
        rw [← hπ_smul] }
  have hW_ideal_le : W_ideal ≤ W := by
    rintro _ ⟨x, hx, rfl⟩
    have hsub : ∀ w ∈ L_ideal, ∀ hw : w ∈ R11 i₁, π ⟨w, hw⟩ ∈ W := by
      intro w hw
      induction hw using AddSubgroup.closure_induction with
      | mem _ h =>
        rcases h with ⟨z, hz, α, hα, rfl⟩
        intro hw'
        have hmem : π ⟨z * φ₁ (α : _), hw'⟩ = R_lin α (π ⟨z, hz⟩) := by
          change π (R_mul α ⟨z, hz⟩) = R_fun α (π ⟨z, hz⟩)
          exact (hR_eq α ⟨z, hz⟩).symm
        rw [hmem, ← Submodule.Quotient.mk_eq_zero W]
        have hq : W.mkQ (R_lin α (π ⟨z, hz⟩)) = R_quot α (W.mkQ (π ⟨z, hz⟩)) := by
          simp only [R_quot]; erw [Submodule.mapQ_apply]
        change W.mkQ (R_lin α (π ⟨z, hz⟩)) = 0
        rw [hq, hRq_all, show ψ_fun α = ψ α from rfl, (RingHom.mem_ker.mp hα), zero_smul]
      | zero => intro _; rw [show (⟨0, _⟩ : R11 i₁) = 0 from rfl, map_zero]; exact W.zero_mem
      | add a b ha hb iha ihb =>
        intro hab
        have ha' := hL_ideal_le ha
        have hb' := hL_ideal_le hb
        have heq : (⟨a + b, hab⟩ : R11 i₁) = ⟨a, ha'⟩ + ⟨b, hb'⟩ := rfl
        rw [heq, map_add]
        exact W.add_mem (iha ha') (ihb hb')
      | neg a ha iha =>
        intro hna
        have ha' := hL_ideal_le ha
        have heq : (⟨-a, hna⟩ : R11 i₁) = -⟨a, ha'⟩ := rfl
        rw [heq, map_neg]
        exact W.neg_mem (iha ha')
    exact hsub x.1 hx x.2
  have hW_ideal_inv : ∀ M, ∀ v ∈ W_ideal, matAct M v ∈ W_ideal := by
    rintro M _ ⟨x, hxL, rfl⟩
    obtain ⟨r, hr⟩ := hρ_surj M
    rw [hmatAct_eq M r hr x]
    exact ⟨_, idealProd11_mul_left φ₁ (fun r hr z hz ↦ R11_mul_left_O1 i₁ hr hz) 𝔭 r.1 r.2 x.1 hxL, rfl⟩
  have hW_ideal_ne : W_ideal ≠ ⊥ := by
    intro hbot
    have h_int : ∀ α ∈ 𝔭, IsIntegral ℤ ((p : ℚ)⁻¹ • (α : QuadraticAlgebra ℚ (D : ℚ) 0)) := by
      intro α hα
      have hp_dvd_α : ∀ a ∈ R11 i₁, a * ((p : ℚ)⁻¹ • φ₁ (α : _)) ∈ R11 i₁ := by
        intro a ha
        have ha_mem : a * φ₁ (α : _) ∈ L_ideal := AddSubgroup.subset_closure ⟨a, ha, α, hα, rfl⟩
        have ha_R11 : a * φ₁ (α : _) ∈ R11 i₁ := hL_ideal_le ha_mem
        have hπ_zero : π ⟨a * φ₁ (α : _), ha_R11⟩ ∈ W_ideal := ⟨_, ha_mem, rfl⟩
        rw [hbot, Submodule.mem_bot] at hπ_zero
        obtain ⟨y, hy⟩ := (hπ_ker ⟨a * φ₁ (α : _), ha_R11⟩).mp hπ_zero
        have hy1 : a * φ₁ (α : _) = (p : ℤ) • y.1 := congrArg Subtype.val hy
        have heq : a * ((p : ℚ)⁻¹ • φ₁ (α : _)) = y.1 := by
          rw [Algebra.mul_smul_comm, hy1, show (p : ℤ) • y.1 = (p : ℚ) • y.1 by ext <;> simp,
            smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp_prime.ne_zero), one_smul]
        rw [heq]; exact y.2
      have hO11 : ((p : ℚ)⁻¹ • φ₁ (α : _)) ∈ O11 i₁ := (mul_mem_R11_iff i₁ _).mp hp_dvd_α
      have hφ_int : IsIntegral ℤ (φ₁ ((p : ℚ)⁻¹ • (α : QuadraticAlgebra ℚ (D : ℚ) 0))) := by
        rw [map_smul]; exact isIntegral_O11 i₁ hO11
      rcases hφ_int with ⟨P, hP_mon, hP_ev⟩
      refine ⟨P, hP_mon, ?_⟩
      apply RingHom.injective φ₁.toRingHom
      rw [map_zero, ← hP_ev]
      have heq : φ₁.toRingHom.comp (algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0)) =
          algebraMap ℤ B11 := by
        ext1; simp
      rw [← heq]
      exact Polynomial.hom_eval₂ P (algebraMap ℤ _) φ₁.toRingHom _
    let ω : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) := ⟨omegaD D, omegaD_isIntegral hD_fund⟩
    let c : ℤ := (ψ ω).val
    have hmem : ω - (c : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
      rw [RingHom.mem_ker, map_sub, map_intCast]
      simp [c]
    obtain ⟨m, n, hmn⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund _).mp (h_int _ hmem)
    have heq : (p : ℚ) • ((m : QuadraticAlgebra ℚ (D : ℚ) 0) +
        (n : QuadraticAlgebra ℚ (D : ℚ) 0) * omegaD D) = omegaD D - (c : ℚ) := by
      rw [← hmn, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp_prime.ne_zero), one_smul]
      have hsub : ((ω - (c : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : 𝓞 _) :
          QuadraticAlgebra ℚ (D : ℚ) 0) = omegaD D - (c : QuadraticAlgebra ℚ (D : ℚ) 0) := by
        push_cast; rfl
      rw [hsub]; ext <;> simp
    have him := congrArg QuadraticAlgebra.im heq
    simp [omegaD] at him
    have hpn : (p : ℤ) * n = 1 := by
      exact_mod_cast (by push_cast; linarith : ((p * n : ℤ) : ℚ) = 1)
    have hp_dvd1 : (p : ℤ) ∣ 1 := ⟨n, hpn.symm⟩
    exact hp_prime.not_dvd_one (Int.ofNat_dvd.mp hp_dvd1)
  have hW_ideal_dim : Module.finrank (ZMod p) W_ideal =
      2 * Module.finrank (ZMod p) (W_ideal.map (matAct e11)) :=
    mat2_submodule_finrank matAct W_ideal hW_ideal_inv
  have hW_ideal_pos : 0 < Module.finrank (ZMod p) W_ideal := by
    by_contra h0
    exact hW_ideal_ne (Submodule.finrank_eq_zero.mp (by omega))
  have hW_ideal_eq : W_ideal = W := by
    apply Submodule.eq_of_le_of_finrank_eq hW_ideal_le
    have hle : Module.finrank (ZMod p) W_ideal ≤ Module.finrank (ZMod p) W :=
      Submodule.finrank_mono hW_ideal_le
    omega
  have hp_mem : ((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
    rw [RingHom.mem_ker, map_intCast]; simp
  refine ⟨𝔭, h𝔭_ne_bot, h𝔭_ne_top, hp_mem, fun z hzL ↦ ?_⟩
  have hπz : π ⟨z, hL₂_le hzL⟩ ∈ W_ideal := by
    rw [hW_ideal_eq]; exact (hW_def _).mpr ⟨⟨z, hL₂_le hzL⟩, hzL, rfl⟩
  obtain ⟨x, hxL, hzx⟩ := hπz
  have hker : π (⟨z, hL₂_le hzL⟩ - x) = 0 := by rw [map_sub, hzx, sub_self]
  obtain ⟨y, hy⟩ := (hπ_ker _).mp hker
  have hz_eq : z = x.1 + y.1 * φ₁ (((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : _) := by
    have hy1 : z - x.1 = (p : ℤ) • y.1 := congrArg Subtype.val hy
    have hpy : (p : ℤ) • y.1 = y.1 * φ₁ (((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : _) := by
      have hcoe : ((((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : QuadraticAlgebra ℚ (D : ℚ) 0)) =
          ((p : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) := by push_cast; rfl
      rw [hcoe, map_intCast]; ext <;> simp <;> ring
    rw [← hpy, ← hy1]; abel
  rw [hz_eq]
  exact L_ideal.add_mem hxL (AddSubgroup.subset_closure ⟨y.1, y.2, _, hp_mem, rfl⟩)

private lemma exists_prime_ideal_dvd_11 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (i₁ : Bool) (φ₁ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    (hφ₁ : φ₁ (omegaD D) ∈ O11 i₁)
    {L₂ : AddSubgroup B11} (hL₂_le : L₂ ≤ R11 i₁)
    (hL₂_mul : ∀ r ∈ O1, ∀ z ∈ L₂, r * z ∈ L₂)
    (hL₂_K : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L₂, z * φ₁ (α : _) ∈ L₂)
    (hL₂_ne : L₂ ≠ ⊥)
    {p : ℕ} [Fact p.Prime] (hp11 : p ≠ 11) (hp_dvd : p ∣ L₂.relIndex (R11 i₁)) :
    ∃ 𝔭 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
      𝔭 ≠ ⊥ ∧ 𝔭 ≠ ⊤ ∧ ((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 ∧
        L₂ ≤ idealProd11 φ₁ (R11 i₁) 𝔭 := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  -- Reduction mod p of `R11 i₁`
  let π : R11 i₁ →+ (Fin 4 → ZMod p) :=
    { toFun := fun x k ↦ (((coordR11Equiv i₁).symm x k : ℤ) : ZMod p)
      map_zero' := by ext k; simp
      map_add' := fun x y ↦ by ext k; simp }
  have hπ_surj : Function.Surjective π := by
    intro v
    refine ⟨coordR11Equiv i₁ (fun k ↦ ((v k).val : ℤ)), ?_⟩
    ext k; simp [π]
  have hπ_ker : ∀ x : R11 i₁, π x = 0 ↔ ∃ y : R11 i₁, x = (p : ℤ) • y := by
    intro x
    constructor
    · intro hx
      have hdvd : ∀ k : Fin 4, (p : ℤ) ∣ (coordR11Equiv i₁).symm x k := by
        intro k
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact congrFun hx k
      refine ⟨coordR11Equiv i₁ (fun k ↦ (coordR11Equiv i₁).symm x k / p), ?_⟩
      apply (coordR11Equiv i₁).symm.injective
      rw [map_zsmul, (coordR11Equiv i₁).symm_apply_apply]
      ext k
      exact (Int.mul_ediv_cancel' (hdvd k)).symm
    · rintro ⟨y, rfl⟩
      ext k
      simp [π]
  -- Image `W` of `L₂` in `Fin 4 → ZMod p`
  let W : Submodule (ZMod p) (Fin 4 → ZMod p) :=
    { carrier := { v | ∃ x : R11 i₁, x.1 ∈ L₂ ∧ π x = v }
      zero_mem' := ⟨0, L₂.zero_mem, map_zero π⟩
      add_mem' := by
        rintro _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
        exact ⟨x₁ + x₂, L₂.add_mem hx₁ hx₂, map_add π x₁ x₂⟩
      smul_mem' := by
        rintro c _ ⟨x, hx, rfl⟩
        refine ⟨(c.val : ℤ) • x, L₂.zsmul_mem hx _, ?_⟩
        ext k
        simp [π] }
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    have hsurj_q : Function.Surjective (fun q : R11 i₁ ⧸ L₂.addSubgroupOf (R11 i₁) ↦ (p : ℤ) • q) := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      have hxW : π x ∈ W := htop ▸ Submodule.mem_top
      obtain ⟨z, hzL, hzx⟩ := hxW
      have hker : π (x - z) = 0 := by rw [map_sub, hzx, sub_self]
      obtain ⟨y, hy⟩ := (hπ_ker (x - z)).mp hker
      refine ⟨QuotientAddGroup.mk y, ?_⟩
      dsimp only
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq]
      change (-((p : ℤ) • y) + x : R11 i₁).1 ∈ L₂
      have heq : -((p : ℤ) • y) + x = z := by
        rw [← hy]; abel
      rw [heq]; exact hzL
    have hidx_pos : 0 < L₂.relIndex (R11 i₁) :=
      relIndex_pos_of_ne_bot_11 i₁ hL₂_le hL₂_mul hL₂_ne
    have hfin : Finite (R11 i₁ ⧸ L₂.addSubgroupOf (R11 i₁)) :=
      Nat.finite_of_card_ne_zero hidx_pos.ne'
    let _ := Fintype.ofFinite (R11 i₁ ⧸ L₂.addSubgroupOf (R11 i₁))
    let g : (R11 i₁ ⧸ L₂.addSubgroupOf (R11 i₁)) →+ (R11 i₁ ⧸ L₂.addSubgroupOf (R11 i₁)) :=
      { toFun := fun q ↦ (p : ℤ) • q
        map_zero' := by simp
        map_add' := fun a b ↦ smul_add (p : ℤ) a b }
    have hbij : Function.Bijective g :=
      ⟨Finite.injective_iff_surjective.mpr hsurj_q, hsurj_q⟩
    have hcard : Fintype.card (R11 i₁ ⧸ L₂.addSubgroupOf (R11 i₁)) = L₂.relIndex (R11 i₁) := by
      rw [← Nat.card_eq_fintype_card]; rfl
    rw [← hcard] at hp_dvd
    obtain ⟨q, hq_ord⟩ := exists_prime_addOrderOf_dvd_card p hp_dvd
    have hq0 : q ≠ 0 := by
      intro h0; subst h0; simp at hq_ord; exact hp_prime.ne_one hq_ord.symm
    have hgq : g q = 0 := by
      change (p : ℤ) • q = 0
      rw [natCast_zsmul, ← hq_ord, addOrderOf_nsmul_eq_zero]
    exact hq0 (hbij.1 (hgq.trans (map_zero g).symm))
  -- Matrix algebra action on `Fin 4 → ZMod p`
  obtain ⟨ρ, hρ_surj, hρ_ker⟩ := exists_mat2_rep_O1_mod_p hp11
  let matActFun : Matrix (Fin 2) (Fin 2) (ZMod p) → (Fin 4 → ZMod p) → (Fin 4 → ZMod p) :=
    fun M v ↦
      let r := Classical.choose (hρ_surj M)
      let x := Classical.choose (hπ_surj v)
      π ⟨r.1 * x.1, R11_mul_left_O1 i₁ r.2 x.2⟩
  have hmatAct_eq : ∀ (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (r : O1) (hr : ρ r = M) (x : R11 i₁),
      matActFun M (π x) = π ⟨r.1 * x.1, R11_mul_left_O1 i₁ r.2 x.2⟩ := by
    intro M r hr x
    dsimp only [matActFun]
    set r₀ := Classical.choose (hρ_surj M)
    set x₀ := Classical.choose (hπ_surj (π x))
    have hr₀ : ρ r₀ = M := Classical.choose_spec (hρ_surj M)
    have hx₀ : π x₀ = π x := Classical.choose_spec (hπ_surj (π x))
    have hdr : ρ (r₀ - r) = 0 := by rw [map_sub, hr₀, hr, sub_self]
    obtain ⟨r', hr'⟩ := (hρ_ker (r₀ - r)).mp hdr
    have hdx : π (x₀ - x) = 0 := by rw [map_sub, hx₀, sub_self]
    obtain ⟨x', hx'⟩ := (hπ_ker (x₀ - x)).mp hdx
    apply sub_eq_zero.mp
    rw [← map_sub]
    have hdiff : (⟨r₀.1 * x₀.1, R11_mul_left_O1 i₁ r₀.2 x₀.2⟩ : R11 i₁) -
        ⟨r.1 * x.1, R11_mul_left_O1 i₁ r.2 x.2⟩ =
        (p : ℤ) • (⟨r'.1 * x₀.1 + r.1 * x'.1,
          R11 i₁ |>.add_mem (R11_mul_left_O1 i₁ r'.2 x₀.2) (R11_mul_left_O1 i₁ r.2 x'.2)⟩ : R11 i₁) := by
      ext1
      have hr'1 : r₀.1 - r.1 = (p : ℤ) • r'.1 := congrArg Subtype.val hr'
      have hx'1 : x₀.1 - x.1 = (p : ℤ) • x'.1 := congrArg Subtype.val hx'
      change r₀.1 * x₀.1 - r.1 * x.1 = (p : ℤ) • (r'.1 * x₀.1 + r.1 * x'.1)
      calc r₀.1 * x₀.1 - r.1 * x.1
          = (r₀.1 - r.1) * x₀.1 + r.1 * (x₀.1 - x.1) := by rw [sub_mul, mul_sub]; abel
        _ = ((p : ℤ) • r'.1) * x₀.1 + r.1 * ((p : ℤ) • x'.1) := by rw [hr'1, hx'1]
        _ = (p : ℤ) • (r'.1 * x₀.1 + r.1 * x'.1) := by
              rw [smul_mul_assoc, mul_smul_comm, smul_add]
    rw [hdiff]
    exact (hπ_ker _).mpr ⟨_, rfl⟩
  let matAct : Matrix (Fin 2) (Fin 2) (ZMod p) →+* Module.End (ZMod p) (Fin 4 → ZMod p) :=
    { toFun := fun M ↦
        { toFun := matActFun M
          map_add' := fun u v ↦ by
            obtain ⟨x, rfl⟩ := hπ_surj u
            obtain ⟨y, rfl⟩ := hπ_surj v
            obtain ⟨r, hr⟩ := hρ_surj M
            rw [← map_add, hmatAct_eq M r hr x, hmatAct_eq M r hr y,
              hmatAct_eq M r hr (x + y), ← map_add]
            congr 1; ext1; change r.1 * (x.1 + y.1) = r.1 * x.1 + r.1 * y.1; rw [mul_add]
          map_smul' := fun c u ↦ by
            obtain ⟨x, rfl⟩ := hπ_surj u
            obtain ⟨r, hr⟩ := hρ_surj M
            have hcx : c • π x = π ((c.val : ℤ) • x) := by
              ext k; simp [π]
            rw [RingHom.id_apply, hcx, hmatAct_eq M r hr ((c.val : ℤ) • x),
              hmatAct_eq M r hr x]
            have heq : (⟨r.1 * ((c.val : ℤ) • x).1,
                R11_mul_left_O1 i₁ r.2 ((c.val : ℤ) • x).2⟩ : R11 i₁) =
                (c.val : ℤ) • ⟨r.1 * x.1, R11_mul_left_O1 i₁ r.2 x.2⟩ := by
              ext1; change r.1 * ((c.val : ℤ) • x.1) = (c.val : ℤ) • (r.1 * x.1)
              rw [mul_smul_comm]
            rw [heq]
            ext k; simp [π] }
      map_one' := by
        apply LinearMap.ext; intro v; obtain ⟨x, rfl⟩ := hπ_surj v
        have h1 : ρ (⟨1, O1.one_mem⟩ : O1) = 1 := map_one ρ
        change matActFun 1 (π x) = π x
        rw [hmatAct_eq 1 ⟨1, O1.one_mem⟩ h1 x]
        congr 1; ext1; exact one_mul x.1
      map_mul' := fun M₁ M₂ ↦ by
        apply LinearMap.ext; intro v; obtain ⟨x, rfl⟩ := hπ_surj v
        obtain ⟨r₁, hr₁⟩ := hρ_surj M₁
        obtain ⟨r₂, hr₂⟩ := hρ_surj M₂
        have hr12 : ρ (r₁ * r₂) = M₁ * M₂ := by rw [map_mul, hr₁, hr₂]
        change matActFun (M₁ * M₂) (π x) = matActFun M₁ (matActFun M₂ (π x))
        rw [hmatAct_eq (M₁ * M₂) (r₁ * r₂) hr12 x, hmatAct_eq M₂ r₂ hr₂ x,
          hmatAct_eq M₁ r₁ hr₁ _]
        congr 1; ext1; exact mul_assoc r₁.1 r₂.1 x.1
      map_zero' := by
        apply LinearMap.ext; intro v; obtain ⟨x, rfl⟩ := hπ_surj v
        have h0 : ρ 0 = 0 := map_zero ρ
        change matActFun 0 (π x) = 0
        rw [hmatAct_eq 0 0 h0 x]
        have : (⟨(0 : O1).1 * x.1, R11_mul_left_O1 i₁ (0 : O1).2 x.2⟩ : R11 i₁) = 0 := by
          ext1; exact zero_mul x.1
        rw [this, map_zero]
      map_add' := fun M₁ M₂ ↦ by
        apply LinearMap.ext; intro v; obtain ⟨x, rfl⟩ := hπ_surj v
        obtain ⟨r₁, hr₁⟩ := hρ_surj M₁
        obtain ⟨r₂, hr₂⟩ := hρ_surj M₂
        have hr12 : ρ (r₁ + r₂) = M₁ + M₂ := by rw [map_add, hr₁, hr₂]
        change matActFun (M₁ + M₂) (π x) = matActFun M₁ (π x) + matActFun M₂ (π x)
        rw [hmatAct_eq (M₁ + M₂) (r₁ + r₂) hr12 x, hmatAct_eq M₁ r₁ hr₁ x,
          hmatAct_eq M₂ r₂ hr₂ x, ← map_add]
        congr 1; ext1; exact add_mul r₁.1 r₂.1 x.1 }
  have hW_inv : ∀ M, ∀ v ∈ W, matAct M v ∈ W := by
    rintro M _ ⟨x, hxL, rfl⟩
    obtain ⟨r, hr⟩ := hρ_surj M
    change matActFun M (π x) ∈ W
    rw [hmatAct_eq M r hr x]
    exact ⟨_, hL₂_mul r.1 r.2 x.1 hxL, rfl⟩
  let e11 : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 0; 0, 0]
  have hfin_even : ∀ U : Submodule (ZMod p) (Fin 4 → ZMod p),
      (∀ M, ∀ u ∈ U, matAct M u ∈ U) →
      Module.finrank (ZMod p) U = 2 * Module.finrank (ZMod p) (U.map (matAct e11)) :=
    fun U hU ↦ mat2_submodule_finrank matAct U hU
  have htop_dim : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Fin 4 → ZMod p)) = 4 := by
    simp
  have htop11 : Module.finrank (ZMod p) ((⊤ : Submodule (ZMod p) (Fin 4 → ZMod p)).map (matAct e11)) = 2 := by
    have h := hfin_even ⊤ (fun M u _ ↦ Submodule.mem_top)
    rw [htop_dim] at h
    omega
  have hW_dim_lt : Module.finrank (ZMod p) W < 4 :=
    lt_of_lt_of_eq (Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hW_ne_top)) htop_dim
  have hW_dim : Module.finrank (ZMod p) W = 2 * Module.finrank (ZMod p) (W.map (matAct e11)) :=
    hfin_even W hW_inv
  have h01 : Module.finrank (ZMod p) (W.map (matAct e11)) = 0 ∨
      Module.finrank (ZMod p) (W.map (matAct e11)) = 1 := by omega
  rcases h01 with h0 | h1
  · have hW0 : Module.finrank (ZMod p) W = 0 := by rw [hW_dim, h0]
    have hW_bot : W = ⊥ := Submodule.finrank_eq_zero.mp hW0
    have hp_ideal_ne : Ideal.span {((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} ≠ ⊤ := by
      intro htop
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
      obtain ⟨α, hα⟩ := htop
      obtain ⟨m, n, hmn⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund α.1).mp α.2
      have h1 : (1 : QuadraticAlgebra ℚ (D : ℚ) 0) = (p : ℚ) • α.1 := by
        have h := congrArg Subtype.val hα
        change (1 : QuadraticAlgebra ℚ (D : ℚ) 0) =
          ((p : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) * α.1 at h
        rw [h]; ext <;> simp
      rw [hmn] at h1
      have hre := congrArg QuadraticAlgebra.re h1
      have him := congrArg QuadraticAlgebra.im h1
      simp only [omegaD, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul,
        QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
        smul_eq_mul, zero_mul, add_zero, zero_add, mul_zero] at hre him
      have hn0 : n = 0 := by
        have hq : ((p * n : ℤ) : ℚ) = 0 := by push_cast; linarith
        have hz : p * n = 0 := by exact_mod_cast hq
        exact (mul_eq_zero.mp hz).resolve_left (Int.natCast_ne_zero.mpr hp_prime.ne_zero)
      rw [hn0] at hre
      have hm1 : (p : ℤ) * m = 1 := by
        exact_mod_cast (by push_cast; linarith : ((p * m : ℤ) : ℚ) = 1)
      have hp_dvd1 : (p : ℤ) ∣ 1 := ⟨m, hm1.symm⟩
      exact hp_prime.not_dvd_one (Int.ofNat_dvd.mp hp_dvd1)
    obtain ⟨𝔭, h𝔭_max, h𝔭_le⟩ := Ideal.exists_le_maximal _ hp_ideal_ne
    refine ⟨𝔭, ?_, h𝔭_max.ne_top, h𝔭_le (Ideal.subset_span rfl), ?_⟩
    · intro hbot
      have hp_mem : ((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 :=
        h𝔭_le (Ideal.subset_span rfl)
      rw [hbot, Ideal.mem_bot] at hp_mem
      have hp0 : ((p : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) = 0 := congrArg Subtype.val hp_mem
      have hre := congrArg QuadraticAlgebra.re hp0
      simp at hre
      exact hp_prime.ne_zero hre
    · intro z hzL
      have hπz : π ⟨z, hL₂_le hzL⟩ ∈ W := ⟨⟨z, hL₂_le hzL⟩, hzL, rfl⟩
      rw [hW_bot, Submodule.mem_bot] at hπz
      obtain ⟨y, hy⟩ := (hπ_ker ⟨z, hL₂_le hzL⟩).mp hπz
      have hz_eq : z = y.1 * φ₁ (((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : _) := by
        have hy1 : z = (p : ℤ) • y.1 := congrArg Subtype.val hy
        have hcoe : ((((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : QuadraticAlgebra ℚ (D : ℚ) 0)) =
            ((p : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) := by push_cast; rfl
        rw [hy1, hcoe, map_intCast]
        ext <;> simp <;> ring
      rw [hz_eq]
      exact AddSubgroup.subset_closure ⟨y.1, y.2, _, h𝔭_le (Ideal.subset_span rfl), rfl⟩
  · have hW2 : Module.finrank (ZMod p) W = 2 := by rw [hW_dim, h1]
    exact exists_prime_ideal_dvd_11_case2 hD_neg hD_fund i₁ φ₁ hφ₁ hL₂_le hL₂_K π hπ_surj hπ_ker
      (fun c x ↦ by ext k; simp [π]) W (fun v ↦ Iff.rfl) ρ hρ_surj matAct hmatAct_eq hW_inv hW2

private lemma j11_ne_zero : j11 ≠ 0 := by
  intro h
  have := congrArg QuaternionAlgebra.imJ h
  simp [j11] at this

private lemma invB11_j11_eq : invB11 j11 = (-1 / 11 : ℚ) • j11 := by
  ext <;> simp [invB11, j11, nrd]; norm_num

private lemma j11Conj_eq_conjB11 (x : B11) : j11Conj x = conjB11 j11_ne_zero x := by
  change (-1 / 11 : ℚ) • (j11 * x * j11) = j11 * x * invB11 j11
  rw [invB11_j11_eq, Algebra.mul_smul_comm]

private lemma j11_mul_R11 (i : Bool) {x : B11} (hx : x ∈ R11 i) : j11 * x ∈ R11 i :=
  R11_mul_left_O1 i j11_mem_O1 hx

private lemma R11_mul_j11 (i : Bool) {x : B11} (hx : x ∈ R11 i) : x * j11 ∈ R11 i := by
  have hj : j11 ∈ O11 i := by cases i; exact j11_mem_O1; exact j11_mem_O2
  exact (mul_mem_R11_iff i j11).mpr hj x hx

private lemma j11Conj_R11 (i : Bool) {x : B11} (hx : x ∈ R11 i) : j11Conj x ∈ R11 i := by
  cases i
  · exact j11Conj_O1 hx
  · change j11Conj x ∈ I12_11
    obtain ⟨v, rfl⟩ := hx
    refine ⟨![v 0 + v 2, v 1, -v 2, -v 1 - v 3], ?_⟩
    change ofCoord basisI12_11 _ = (-1 / 11 : ℚ) • (j11 * ofCoord basisI12_11 v * j11)
    ext <;> (simp [j11, ofCoord_I12_11]; ring)

private lemma invB11_j11_mul_mem_R11_iff_mul_invB11_j11 (i : Bool) (z : B11) :
    invB11 j11 * z ∈ R11 i ↔ z * invB11 j11 ∈ R11 i := by
  constructor
  · intro h
    have h1 : j11Conj (invB11 j11 * z) ∈ R11 i := j11Conj_R11 i h
    rw [j11Conj_eq_conjB11] at h1
    have heq : conjB11 j11_ne_zero (invB11 j11 * z) = z * invB11 j11 := by
      change j11 * (invB11 j11 * z) * invB11 j11 = z * invB11 j11
      rw [← mul_assoc, mul_invB11 j11_ne_zero, one_mul]
    rwa [heq] at h1
  · intro h
    have h1 : j11Conj (z * invB11 j11) ∈ R11 i := j11Conj_R11 i h
    rw [j11Conj_eq_conjB11] at h1
    have heq : conjB11 j11_ne_zero (z * invB11 j11) = invB11 j11 * z := by
      change j11 * (z * invB11 j11) * invB11 j11 = invB11 j11 * z
      rw [invB11_j11_eq]
      ext <;> simp [j11] <;> ring
    rwa [heq] at h1

private lemma invB11_j11_mul_O1_iff (v : Fin 4 → ℤ) :
    invB11 j11 * ofCoord basisO1 v ∈ O1 ↔
      (11 : ℤ) ∣ (v 0 ^ 2 + v 0 * v 2 + 3 * v 2 ^ 2 + v 1 ^ 2 + v 1 * v 3 + 3 * v 3 ^ 2) := by
  have h11_sq : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
  constructor
  · rintro ⟨w, hw⟩
    have hmul : ofCoord basisO1 v = j11 * ofCoord basisO1 w := by
      calc ofCoord basisO1 v = j11 * (invB11 j11 * ofCoord basisO1 v) := by
            rw [← mul_assoc, mul_invB11 j11_ne_zero, one_mul]
        _ = j11 * ofCoord basisO1 w := by rw [← hw]
    have hnr : nrd (ofCoord basisO1 v) = 11 * nrd (ofCoord basisO1 w) := by
      rw [hmul, nrd_mul_B11, nrd_j11]
    have hnr_v : nrd (ofCoord basisO1 v) =
        ((v 0 ^ 2 + v 0 * v 2 + 3 * v 2 ^ 2 + v 1 ^ 2 + v 1 * v 3 + 3 * v 3 ^ 2 : ℤ) : ℚ) := by
      simp [nrd, TauTrack.GrossZagier.ofCoord_O1]; ring
    have hnr_w : nrd (ofCoord basisO1 w) =
        ((w 0 ^ 2 + w 0 * w 2 + 3 * w 2 ^ 2 + w 1 ^ 2 + w 1 * w 3 + 3 * w 3 ^ 2 : ℤ) : ℚ) := by
      simp [nrd, TauTrack.GrossZagier.ofCoord_O1]; ring
    rw [hnr_v, hnr_w] at hnr
    refine ⟨w 0 ^ 2 + w 0 * w 2 + 3 * w 2 ^ 2 + w 1 ^ 2 + w 1 * w 3 + 3 * w 3 ^ 2, ?_⟩
    exact_mod_cast hnr
  · intro hdvd
    have h4 : (11 : ℤ) ∣ (2 * v 0 + v 2) ^ 2 + (2 * v 1 + v 3) ^ 2 := by
      have hid : (2 * v 0 + v 2) ^ 2 + (2 * v 1 + v 3) ^ 2 =
          4 * (v 0 ^ 2 + v 0 * v 2 + 3 * v 2 ^ 2 + v 1 ^ 2 + v 1 * v 3 + 3 * v 3 ^ 2) -
            11 * (v 2 ^ 2 + v 3 ^ 2) := by ring
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_right hdvd 4) (dvd_mul_right 11 _)
    have hz : ((2 * v 0 + v 2 : ℤ) : ZMod 11) ^ 2 + ((2 * v 1 + v 3 : ℤ) : ZMod 11) ^ 2 = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr h4
      simpa using this
    obtain ⟨ha, hb⟩ := h11_sq _ _ hz
    have hd1 : (11 : ℤ) ∣ (2 * v 0 + v 2) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp ha
    have hd2 : (11 : ℤ) ∣ (2 * v 1 + v 3) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp hb
    obtain ⟨k1, hk1⟩ := hd1
    obtain ⟨k2, hk2⟩ := hd2
    -- Note `k1 ≡ v 2 (mod 2)` and `k2 ≡ v 3 (mod 2)`
    have h2_1 : (2 : ℤ) ∣ (v 2 - k1) := by omega
    have h2_2 : (2 : ℤ) ∣ (v 3 - k2) := by omega
    obtain ⟨w0, hw0⟩ := h2_1
    obtain ⟨w1, hw1⟩ := h2_2
    refine ⟨![w0 + k1, -w1 - k2, -k1, k2], ?_⟩
    have hv0 : (v 0 : ℚ) = (11 * k1 - (2 * w0 + k1)) / 2 := by
      have : 2 * v 0 = 11 * k1 - (2 * w0 + k1) := by omega
      linarith [show (2 : ℚ) * (v 0 : ℚ) = 11 * (k1 : ℚ) - (2 * (w0 : ℚ) + (k1 : ℚ)) by exact_mod_cast this]
    have hv1 : (v 1 : ℚ) = (11 * k2 - (2 * w1 + k2)) / 2 := by
      have : 2 * v 1 = 11 * k2 - (2 * w1 + k2) := by omega
      linarith [show (2 : ℚ) * (v 1 : ℚ) = 11 * (k2 : ℚ) - (2 * (w1 : ℚ) + (k2 : ℚ)) by exact_mod_cast this]
    have hv2 : (v 2 : ℚ) = 2 * w0 + k1 := by exact_mod_cast (by omega : v 2 = 2 * w0 + k1)
    have hv3 : (v 3 : ℚ) = 2 * w1 + k2 := by exact_mod_cast (by omega : v 3 = 2 * w1 + k2)
    rw [invB11_j11_eq]
    ext <;> (simp [j11, TauTrack.GrossZagier.ofCoord_O1, hv0, hv1, hv2, hv3]; ring)

private lemma I12_11_mul_star_I12_11_div2 {x z : B11} (hx : x ∈ I12_11) (hz : z ∈ I12_11) :
    (1 / 2 : ℚ) • (x * star z) ∈ O1 := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hz
  refine ⟨![2 * u 0 * v 0 + u 0 * v 2 + u 1 * v 0 + 2 * u 1 * v 1 + u 1 * v 2 + u 1 * v 3 +
      u 2 * v 0 + 2 * u 2 * v 2 + u 3 * v 1 + u 3 * v 2 + 2 * u 3 * v 3,
    -u 0 * v 1 - u 0 * v 2 - 2 * u 0 * v 3 + u 1 * v 0 - u 1 * v 2 + u 2 * v 0 +
      u 2 * v 1 - u 2 * v 3 + 2 * u 3 * v 0 + u 3 * v 2,
    u 0 * v 1 - u 1 * v 0 - u 1 * v 2 + u 2 * v 1 + u 2 * v 3 - u 3 * v 2,
    u 0 * v 2 - u 1 * v 3 - u 2 * v 0 + u 3 * v 1], ?_⟩
  ext <;> (simp [ofCoord_I12_11, TauTrack.GrossZagier.ofCoord_O1]; ring)

private lemma mem_I12_11_of_eleven_smul {x : B11} (hx : x ∈ O1)
    (h11 : (11 : ℤ) • x ∈ I12_11) : x ∈ I12_11 := by
  obtain ⟨u, rfl⟩ := hx
  have h11' : ofCoord basisO1 (fun k ↦ 11 * u k) ∈ I12_11 := by
    have heq : ofCoord basisO1 (fun k ↦ 11 * u k) = (11 : ℤ) • ofCoord basisO1 u := by
      ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring
    rwa [heq]
  rw [mem_I12_11_iff_mod2] at h11' ⊢
  have heq : (fun i ↦ ((11 * u i : ℤ) : ZMod 2)) = (fun i ↦ (u i : ZMod 2)) := by
    ext i
    push_cast
    have h11 : (11 : ZMod 2) = 1 := by decide
    rw [h11, one_mul]
  rwa [heq] at h11'

private lemma le_j11_mul_R11_of_eleven_dvd_relIndex (i₁ : Bool)
    {L : AddSubgroup B11} (hL_le : L ≤ R11 i₁)
    (hL_mul : ∀ r ∈ O1, ∀ z ∈ L, r * z ∈ L) (hL_ne : L ≠ ⊥)
    (h11_dvd : 11 ∣ L.relIndex (R11 i₁)) :
    ∀ z ∈ L, invB11 j11 * z ∈ R11 i₁ := by
  intro z hzL
  by_contra hnot
  have hzO1 : z ∈ O1 := R11_le_O1 i₁ (hL_le hzL)
  obtain ⟨vz, hvz⟩ := hzO1
  set nz : ℤ := vz 0 ^ 2 + vz 0 * vz 2 + 3 * vz 2 ^ 2 + vz 1 ^ 2 + vz 1 * vz 3 + 3 * vz 3 ^ 2
  have hnz_eq : nrd z = (nz : ℚ) := by
    rw [← hvz]; simp [nrd, TauTrack.GrossZagier.ofCoord_O1, nz]; ring
  have hnot_O1 : invB11 j11 * z ∉ O1 := by
    intro hO1
    apply hnot
    cases i₁
    · exact hO1
    · apply mem_I12_11_of_eleven_smul hO1
      have h11_eq : (11 : ℤ) • (invB11 j11 * z) = -j11 * z := by
        rw [invB11_j11_eq, ← smul_mul_assoc]
        congr 1
        ext <;> simp [j11]; norm_num
      rw [h11_eq]
      have hj_neg : -j11 ∈ O1 := O1.neg_mem j11_mem_O1
      exact R11_mul_left_O1 true hj_neg (hL_le hzL)
  have hnot_dvd11 : ¬ (11 : ℤ) ∣ nz := by
    intro hdvd
    exact hnot_O1 (hvz ▸ (invB11_j11_mul_O1_iff vz).mpr hdvd)
  have hsurj11 : Function.Surjective (fun q : R11 i₁ ⧸ L.addSubgroupOf (R11 i₁) ↦ (11 : ℤ) • q) := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    cases i₁
    · -- `R11 false = O1`
      have hcop : IsCoprime nz (11 : ℤ) :=
        ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 11)).coprime_iff_not_dvd.mpr hnot_dvd11).symm
      obtain ⟨a, b, hab⟩ := hcop
      have hstar_O1 : star z ∈ O1 := by
        refine ⟨![vz 0 + vz 2, -vz 1, -vz 2, -vz 3], ?_⟩
        rw [← hvz]; ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring
      have hmemL : x.1 * ((a : ℤ) • star z) * z ∈ L := by
        have hr : x.1 * ((a : ℤ) • star z) ∈ O1 :=
          O1.mul_mem x.2 (O1.toAddSubgroup.zsmul_mem hstar_O1 a)
        exact hL_mul _ hr z hzL
      have hmul_eq : x.1 * ((a : ℤ) • star z) * z = (a * nz : ℤ) • x.1 := by
        have hsz : star z * z = (⟨(nz : ℚ), 0, 0, 0⟩ : B11) := by
          rw [← hnz_eq]; ext <;> simp [nrd] <;> ring
        rw [mul_assoc, Algebra.smul_mul_assoc, hsz]
        ext <;> (simp; ring)
      refine ⟨QuotientAddGroup.mk (b • x), ?_⟩
      dsimp only
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq]
      change (-((11 : ℤ) • (b • x.1)) + x.1) ∈ L
      have heq : -((11 : ℤ) • (b • x.1)) + x.1 = (a * nz : ℤ) • x.1 := by
        have h1 : a * nz = 1 - 11 * b := by linarith
        rw [h1, sub_smul, one_smul, mul_smul]; abel
      rw [heq, ← hmul_eq]
      exact hmemL
    · -- `R11 true = I12_11`
      have h2_dvd : (2 : ℤ) ∣ nz := by
        obtain ⟨u, hu⟩ := hL_le hzL
        have hq2 : (nz : ℚ) = 2 * ((2 * u 0 ^ 2 + 2 * u 1 ^ 2 + 2 * u 2 ^ 2 + 2 * u 3 ^ 2 +
            u 0 * u 1 + 2 * u 0 * u 2 + u 1 * u 2 + 2 * u 1 * u 3 + u 2 * u 3 : ℤ) : ℚ) := by
          rw [← hnz_eq, ← hu]; simp [nrd, ofCoord_I12_11]; ring
        exact ⟨2 * u 0 ^ 2 + 2 * u 1 ^ 2 + 2 * u 2 ^ 2 + 2 * u 3 ^ 2 +
          u 0 * u 1 + 2 * u 0 * u 2 + u 1 * u 2 + 2 * u 1 * u 3 + u 2 * u 3,
          by exact_mod_cast hq2⟩
      obtain ⟨k, hk⟩ := h2_dvd
      have hnot_dvd_k : ¬ (11 : ℤ) ∣ k := fun h ↦ hnot_dvd11 (hk ▸ dvd_mul_of_dvd_right h 2)
      have hcop : IsCoprime k (11 : ℤ) :=
        ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 11)).coprime_iff_not_dvd.mpr hnot_dvd_k).symm
      obtain ⟨a, b, hab⟩ := hcop
      have hr : (1 / 2 : ℚ) • (x.1 * star z) ∈ O1 :=
        I12_11_mul_star_I12_11_div2 x.2 (hL_le hzL)
      have hmemL : ((a : ℤ) • ((1 / 2 : ℚ) • (x.1 * star z))) * z ∈ L :=
        hL_mul _ (O1.toAddSubgroup.zsmul_mem hr a) z hzL
      have hmul_eq : ((a : ℤ) • ((1 / 2 : ℚ) • (x.1 * star z))) * z = (a * k : ℤ) • x.1 := by
        have hsz : star z * z = (⟨2 * (k : ℚ), 0, 0, 0⟩ : B11) := by
          have hk' : (nz : ℚ) = 2 * (k : ℚ) := by exact_mod_cast hk
          rw [← hk', ← hnz_eq]; ext <;> simp [nrd] <;> ring
        rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, mul_assoc, hsz]
        ext <;> (simp; ring)
      refine ⟨QuotientAddGroup.mk (b • x), ?_⟩
      dsimp only
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq]
      change (-((11 : ℤ) • (b • x.1)) + x.1) ∈ L
      have heq : -((11 : ℤ) • (b • x.1)) + x.1 = (a * k : ℤ) • x.1 := by
        have h1 : a * k = 1 - 11 * b := by linarith
        rw [h1, sub_smul, one_smul, mul_smul]; abel
      rw [heq, ← hmul_eq]
      exact hmemL
  have hidx_pos : 0 < L.relIndex (R11 i₁) := relIndex_pos_of_ne_bot_11 i₁ hL_le hL_mul hL_ne
  have hfin : Finite (R11 i₁ ⧸ L.addSubgroupOf (R11 i₁)) :=
    Nat.finite_of_card_ne_zero hidx_pos.ne'
  let _ := Fintype.ofFinite (R11 i₁ ⧸ L.addSubgroupOf (R11 i₁))
  let g : (R11 i₁ ⧸ L.addSubgroupOf (R11 i₁)) →+ (R11 i₁ ⧸ L.addSubgroupOf (R11 i₁)) :=
    { toFun := fun q ↦ (11 : ℤ) • q
      map_zero' := by simp
      map_add' := fun a b ↦ smul_add (11 : ℤ) a b }
  have hbij : Function.Bijective g := ⟨Finite.injective_iff_surjective.mpr hsurj11, hsurj11⟩
  have hcard : Fintype.card (R11 i₁ ⧸ L.addSubgroupOf (R11 i₁)) = L.relIndex (R11 i₁) := by
    rw [← Nat.card_eq_fintype_card]; rfl
  rw [← hcard] at h11_dvd
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨q, hq_ord⟩ := exists_prime_addOrderOf_dvd_card 11 h11_dvd
  have hq0 : q ≠ 0 := by intro h0; subst h0; simp at hq_ord
  have hgq : g q = 0 := by
    change (11 : ℤ) • q = 0
    rw [show (11 : ℤ) • q = (11 : ℕ) • q from rfl, ← hq_ord, addOrderOf_nsmul_eq_zero]
  exact hq0 (hbij.1 (hgq.trans (map_zero g).symm))

private lemma idealProd11_span_int {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    (L : AddSubgroup B11) (hLK : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L, z * φ (α : _) ∈ L)
    (m : ℤ) :
    idealProd11 φ L (Ideal.span {(m : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) =
      L.map (AddMonoidHom.mulLeft ((m : ℚ) : B11)) := by
  refine le_antisymm ?_ ?_
  · rw [idealProd11, AddSubgroup.closure_le]
    rintro _ ⟨z, hz, α, hα, rfl⟩
    rw [Ideal.mem_span_singleton] at hα
    obtain ⟨β, rfl⟩ := hα
    refine ⟨z * φ (β : _), hLK β z hz, ?_⟩
    change ((m : ℚ) : B11) * (z * φ (β : _)) = z * φ (((m : 𝓞 _) * β : 𝓞 _) : _)
    have hcoe : (((m : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) * β : 𝓞 _) : QuadraticAlgebra ℚ (D : ℚ) 0) =
        ((m : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) * (β : _) := by push_cast; rfl
    rw [hcoe, map_mul, map_intCast]
    ext <;> simp <;> ring
  · rintro _ ⟨z, hz, rfl⟩
    refine AddSubgroup.subset_closure ⟨z, hz, (m : 𝓞 _), Ideal.subset_span rfl, ?_⟩
    change ((m : ℚ) : B11) * z =
      z * φ (((m : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : QuadraticAlgebra ℚ (D : ℚ) 0))
    have hcoe : (((m : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : QuadraticAlgebra ℚ (D : ℚ) 0)) =
        ((m : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) := by rfl
    rw [hcoe, map_intCast]
    ext <;> simp <;> ring

private lemma idealProd11_map_mulLeft {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    (L : AddSubgroup B11) (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (c : B11) :
    idealProd11 φ (L.map (AddMonoidHom.mulLeft c)) 𝔞 =
      (idealProd11 φ L 𝔞).map (AddMonoidHom.mulLeft c) := by
  refine le_antisymm ?_ ?_
  · rw [idealProd11, AddSubgroup.closure_le]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, α, hα, rfl⟩
    refine ⟨z * φ (α : _), AddSubgroup.subset_closure ⟨z, hz, α, hα, rfl⟩, ?_⟩
    exact (mul_assoc c z _).symm
  · rintro _ ⟨w, hw, rfl⟩
    induction hw using AddSubgroup.closure_induction with
    | mem _ h =>
      rcases h with ⟨z, hz, α, hα, rfl⟩
      refine AddSubgroup.subset_closure ⟨c * z, ⟨z, hz, rfl⟩, α, hα, ?_⟩
      exact (mul_assoc c z _).symm
    | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact AddSubgroup.add_mem _ hx hy
    | neg x _ hx => rw [map_neg]; exact AddSubgroup.neg_mem _ hx

private lemma isIntegral_of_right_mul_O1_leftIdeal {L : AddSubgroup B11}
    (hL_le : L ≤ O1.toAddSubgroup) (hL_mul : ∀ r ∈ O1, ∀ z ∈ L, r * z ∈ L) (hL_ne : L ≠ ⊥)
    {y : B11} (hy : ∀ z ∈ L, z * y ∈ L) : IsIntegral ℤ y := by
  rcases leftIdeal_O1_two_classes L hL_le hL_mul hL_ne with ⟨g, hg, hLg⟩ | ⟨g, hg, hLg⟩
  · have hO1 : conjB11 hg y ∈ O1 := by
      have h1 : g ∈ L := hLg ▸ ⟨1, O1.one_mem, one_mul g⟩
      have h2 : g * y ∈ L := hy g h1
      rw [hLg] at h2
      obtain ⟨r, hr, hrg⟩ := h2
      change g * y * invB11 g ∈ O1
      rw [← show r * g = g * y from hrg, mul_assoc, mul_invB11 hg, mul_one]
      exact hr
    have hconj_int : IsIntegral ℤ (conjB11 hg y) := isIntegral_O11 false hO1
    have hback := hconj_int.map ((conjB11 hg).symm.restrictScalars ℤ).toAlgHom
    simpa using hback
  · have hO2 : conjB11 hg y ∈ O2 := by
      rw [← mul_mem_I12_11_iff_mem_O2]
      intro a ha
      have h1 : a * g ∈ L := hLg ▸ ⟨a, ha, rfl⟩
      have h2 : (a * g) * y ∈ L := hy _ h1
      rw [hLg] at h2
      obtain ⟨a', ha', ha'g⟩ := h2
      change a * (g * y * invB11 g) ∈ I12_11
      have heq : a * (g * y * invB11 g) = (a * g * y) * invB11 g := by simp only [mul_assoc]
      rw [heq, ← show a' * g = a * g * y from ha'g, mul_assoc, mul_invB11 hg, mul_one]
      exact ha'
    have hconj_int : IsIntegral ℤ (conjB11 hg y) := isIntegral_O11 true hO2
    have hback := hconj_int.map ((conjB11 hg).symm.restrictScalars ℤ).toAlgHom
    simpa using hback

private lemma exists_ideal_mul_j11_pow {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (i₁ : Bool) (φ₁ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    (hφ₁ : φ₁ (omegaD D) ∈ O11 i₁)
    {L : AddSubgroup B11} (hL_le : L ≤ R11 i₁)
    (hL_mul : ∀ r ∈ O1, ∀ z ∈ L, r * z ∈ L)
    (hL_K : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L, z * φ₁ (α : _) ∈ L)
    (hL_ne : L ≠ ⊥) :
    ∃ (k : ℕ) (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))),
      𝔞 ≠ ⊥ ∧ L = (idealProd11 φ₁ (R11 i₁) 𝔞).map (AddMonoidHom.mulLeft (j11 ^ k)) := by
  have hR11_K : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ R11 i₁, z * φ₁ (α : _) ∈ R11 i₁ :=
    fun α z hz ↦ (mul_mem_R11_iff i₁ _).mpr (algHom_mem_O11 hD_neg hD_fund i₁ φ₁ hφ₁ α) z hz
  -- Strong induction on `n = L.relIndex (R11 i₁)`
  suffices h : ∀ n : ℕ, ∀ L : AddSubgroup B11, L.relIndex (R11 i₁) = n →
      L ≤ R11 i₁ → (∀ r ∈ O1, ∀ z ∈ L, r * z ∈ L) →
      (∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L, z * φ₁ (α : _) ∈ L) →
      L ≠ ⊥ →
      ∃ (k : ℕ) (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))),
        𝔞 ≠ ⊥ ∧ L = (idealProd11 φ₁ (R11 i₁) 𝔞).map (AddMonoidHom.mulLeft (j11 ^ k)) by
    exact h (L.relIndex (R11 i₁)) L rfl hL_le hL_mul hL_K hL_ne
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L hn hL_le hL_mul hL_K hL_ne
    have hn_pos : 0 < n := hn ▸ relIndex_pos_of_ne_bot_11 i₁ hL_le hL_mul hL_ne
    by_cases hn1 : n = 1
    · refine ⟨0, ⊤, top_ne_bot, ?_⟩
      rw [pow_zero, idealProd11_top φ₁ hR11_K]
      have hL_eq : L = R11 i₁ := by
        have hrel1 : L.relIndex (R11 i₁) = 1 := hn.trans hn1
        have htop : L.addSubgroupOf (R11 i₁) = ⊤ :=
          AddSubgroup.index_eq_one.mp hrel1
        refine le_antisymm hL_le fun x hx ↦ ?_
        have hx' : (⟨x, hx⟩ : R11 i₁) ∈ L.addSubgroupOf (R11 i₁) := htop ▸ AddSubgroup.mem_top _
        exact hx'
      rw [hL_eq]
      ext x
      simp only [AddSubgroup.mem_map, AddMonoidHom.coe_mulLeft, one_mul, exists_eq_right]
    · have hn_gt1 : 1 < n := by omega
      let p := n.minFac
      have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
      have : Fact p.Prime := ⟨hp_prime⟩
      have hp_dvd : p ∣ L.relIndex (R11 i₁) := hn ▸ Nat.minFac_dvd n
      by_cases hp11 : p = 11
      · -- Case `p = 11`: factor out `j11` on the left
        rw [hp11] at hp_dvd
        have hL_j11 : ∀ z ∈ L, invB11 j11 * z ∈ R11 i₁ :=
          le_j11_mul_R11_of_eleven_dvd_relIndex i₁ hL_le hL_mul hL_ne hp_dvd
        let L' : AddSubgroup B11 := L.map (AddMonoidHom.mulLeft (invB11 j11))
        have hL'_le : L' ≤ R11 i₁ := by rintro _ ⟨z, hz, rfl⟩; exact hL_j11 z hz
        have hL'_mul : ∀ r ∈ O1, ∀ z ∈ L', r * z ∈ L' := by
          rintro r hr _ ⟨z, hz, rfl⟩
          refine ⟨j11Conj r * z, hL_mul _ (j11Conj_O1 hr) z hz, ?_⟩
          change invB11 j11 * (j11Conj r * z) = r * (invB11 j11 * z)
          rw [j11Conj_eq_conjB11]
          change invB11 j11 * (j11 * r * invB11 j11 * z) = r * (invB11 j11 * z)
          calc invB11 j11 * (j11 * r * invB11 j11 * z)
              = (invB11 j11 * j11) * r * (invB11 j11 * z) := by simp only [mul_assoc]
            _ = r * (invB11 j11 * z) := by rw [invB11_mul j11_ne_zero, one_mul]
        have hL'_K : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L', z * φ₁ (α : _) ∈ L' := by
          rintro α _ ⟨z, hz, rfl⟩
          refine ⟨z * φ₁ (α : _), hL_K α z hz, ?_⟩
          change invB11 j11 * (z * φ₁ (α : _)) = (invB11 j11 * z) * φ₁ (α : _)
          rw [mul_assoc]
        have hL'_ne : L' ≠ ⊥ := by
          intro hbot
          apply hL_ne
          ext z; simp only [AddSubgroup.mem_bot]
          refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ L.zero_mem⟩
          have hz' : invB11 j11 * z ∈ L' := ⟨z, hz, rfl⟩
          rw [hbot, AddSubgroup.mem_bot] at hz'
          calc z = j11 * (invB11 j11 * z) := by rw [← mul_assoc, mul_invB11 j11_ne_zero, one_mul]
            _ = 0 := by rw [hz', mul_zero]
        have hL_eq_map : L = L'.map (AddMonoidHom.mulLeft j11) := by
          ext z; constructor
          · intro hz
            refine ⟨invB11 j11 * z, ⟨z, hz, rfl⟩, ?_⟩
            change j11 * (invB11 j11 * z) = z
            rw [← mul_assoc, mul_invB11 j11_ne_zero, one_mul]
          · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
            change j11 * (invB11 j11 * w) ∈ L
            rwa [← mul_assoc, mul_invB11 j11_ne_zero, one_mul]
        -- Show `L'.relIndex (R11 i₁) < n`
        let R₁ : AddSubgroup B11 := (R11 i₁).map (AddMonoidHom.mulLeft j11)
        have hR₁_le : R₁ ≤ R11 i₁ := by rintro _ ⟨x, hx, rfl⟩; exact j11_mul_R11 i₁ hx
        have hL_le_R₁ : L ≤ R₁ := by
          rw [hL_eq_map]; exact AddSubgroup.map_mono hL'_le
        have hR₁_ne : R₁ ≠ R11 i₁ := by
          intro heq
          cases i₁
          · have h1 : (1 : B11) ∈ R₁ := heq ▸ O1.one_mem
            rcases h1 with ⟨x, hxO1, hx1⟩
            have hx_eq : invB11 j11 = x := by
              calc invB11 j11 = invB11 j11 * (j11 * x) := by rw [show j11 * x = 1 from hx1, mul_one]
                _ = x := by rw [← mul_assoc, invB11_mul j11_ne_zero, one_mul]
            have h11 : (11 : ℤ) ∣ (1 : ℤ) := by
              have h1O1 : invB11 j11 * ofCoord basisO1 ![1, 0, 0, 0] ∈ O1 := by
                rw [TauTrack.GrossZagier.ofCoord_one_O1, mul_one, hx_eq]; exact hxO1
              simpa using (invB11_j11_mul_O1_iff ![1, 0, 0, 0]).mp h1O1
            omega
          · have h2 : (ofCoord basisI12_11 ![1, 0, 0, 0]) ∈ R₁ := heq ▸ ⟨![1, 0, 0, 0], rfl⟩
            rcases h2 with ⟨x, hxI, hx2⟩
            have h2_eq : ofCoord basisI12_11 ![1, 0, 0, 0] = ofCoord basisO1 ![2, 0, 0, 0] := by
              ext <;> simp [ofCoord_I12_11, TauTrack.GrossZagier.ofCoord_O1]
            have h11 : (11 : ℤ) ∣ (4 : ℤ) := by
              have h2O1 : invB11 j11 * ofCoord basisO1 ![2, 0, 0, 0] ∈ O1 := by
                rw [← h2_eq, ← show j11 * x = ofCoord basisI12_11 ![1, 0, 0, 0] from hx2,
                  ← mul_assoc, invB11_mul j11_ne_zero, one_mul]
                exact R11_le_O1 true hxI
              simpa using (invB11_j11_mul_O1_iff ![2, 0, 0, 0]).mp h2O1
            omega
        have hmul_inj : Function.Injective (AddMonoidHom.mulLeft j11) := by
          intro a b hab
          have := congrArg (invB11 j11 * ·) hab
          simpa only [AddMonoidHom.coe_mulLeft, ← mul_assoc, invB11_mul j11_ne_zero, one_mul] using this
        have hrel_eq : L.relIndex R₁ = L'.relIndex (R11 i₁) := by
          rw [hL_eq_map]
          exact AddSubgroup.relIndex_map_map_of_injective L' (R11 i₁) hmul_inj
        have hR₁_gt1 : 1 < R₁.relIndex (R11 i₁) := by
          have hpos : 0 < R₁.relIndex (R11 i₁) := by
            have hmul := AddSubgroup.relIndex_mul_relIndex L R₁ (R11 i₁) hL_le_R₁ hR₁_le
            rw [hn] at hmul
            exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
          have hne1 : R₁.relIndex (R11 i₁) ≠ 1 := by
            intro h1
            apply hR₁_ne
            have htop : R₁.addSubgroupOf (R11 i₁) = ⊤ := AddSubgroup.index_eq_one.mp h1
            refine le_antisymm hR₁_le fun x hx ↦ ?_
            have hx' : (⟨x, hx⟩ : R11 i₁) ∈ R₁.addSubgroupOf (R11 i₁) := htop ▸ AddSubgroup.mem_top _
            exact hx'
          omega
        have hlt : L'.relIndex (R11 i₁) < n := by
          have hmul := AddSubgroup.relIndex_mul_relIndex L R₁ (R11 i₁) hL_le_R₁ hR₁_le
          rw [hn, hrel_eq] at hmul
          have hpos' : 0 < L'.relIndex (R11 i₁) :=
            relIndex_pos_of_ne_bot_11 i₁ hL'_le hL'_mul hL'_ne
          nlinarith
        obtain ⟨k, 𝔞, h𝔞_ne, hL'_eq⟩ := ih (L'.relIndex (R11 i₁)) hlt L' rfl hL'_le hL'_mul hL'_K hL'_ne
        refine ⟨k + 1, 𝔞, h𝔞_ne, ?_⟩
        rw [hL_eq_map, hL'_eq, AddSubgroup.map_map]
        congr 1; ext1 z
        change j11 * (j11 ^ k * z) = j11 ^ (k + 1) * z
        rw [pow_succ', mul_assoc]
      · -- Case `p ≠ 11`: factor out a prime ideal `𝔭` of `𝓞 K`
        obtain ⟨𝔭, h𝔭_ne, h𝔭_top, hp_mem, hL_le_𝔭⟩ :=
          exists_prime_ideal_dvd_11 hD_neg hD_fund i₁ φ₁ hφ₁ hL_le hL_mul hL_K hL_ne hp11 hp_dvd
        have hspan_le : Ideal.span {((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} ≤ 𝔭 :=
          Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem)
        obtain ⟨𝔮, h𝔮_eq⟩ := Ideal.dvd_iff_le.mpr hspan_le
        have hp_ne_OK : ((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ≠ 0 := by
          intro h0
          have hre := congrArg (fun x : 𝓞 _ ↦ (x : QuadraticAlgebra ℚ (D : ℚ) 0).re) h0
          simp at hre
          exact hp_prime.ne_zero hre
        have h𝔮_ne : 𝔮 ≠ ⊥ := by
          intro hbot
          rw [hbot, Ideal.mul_bot] at h𝔮_eq
          exact hp_ne_OK (Ideal.span_singleton_eq_bot.mp h𝔮_eq)
        have hL𝔮_le : idealProd11 φ₁ L 𝔮 ≤ (R11 i₁).map (AddMonoidHom.mulLeft ((p : ℚ) : B11)) := by
          calc idealProd11 φ₁ L 𝔮
              ≤ idealProd11 φ₁ (idealProd11 φ₁ (R11 i₁) 𝔭) 𝔮 := by
                  rw [idealProd11, AddSubgroup.closure_le]
                  rintro _ ⟨z, hz, α, hα, rfl⟩
                  exact AddSubgroup.subset_closure ⟨z, hL_le_𝔭 hz, α, hα, rfl⟩
            _ = idealProd11 φ₁ (R11 i₁) (𝔭 * 𝔮) := idealProd11_mul_ideal φ₁ (R11 i₁) 𝔭 𝔮
            _ = idealProd11 φ₁ (R11 i₁) (Ideal.span {((p : ℤ) : 𝓞 _)}) := by rw [← h𝔮_eq]
            _ = (R11 i₁).map (AddMonoidHom.mulLeft (((p : ℤ) : ℚ) : B11)) :=
                  idealProd11_span_int φ₁ (R11 i₁) hR11_K p
            _ = (R11 i₁).map (AddMonoidHom.mulLeft ((p : ℚ) : B11)) := by simp
        let L' : AddSubgroup B11 :=
          (idealProd11 φ₁ L 𝔮).map (AddMonoidHom.mulLeft (((p : ℚ)⁻¹ : ℚ) : B11))
        have hp_q0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
        have hpinv_mul_p : (((p : ℚ)⁻¹ : ℚ) : B11) * ((p : ℚ) : B11) = 1 := by
          ext <;> simp [hp_q0]
        have hL'_le : L' ≤ R11 i₁ := by
          rintro _ ⟨w, hw, rfl⟩
          obtain ⟨x, hx, hwx⟩ := hL𝔮_le hw
          change (((p : ℚ)⁻¹ : ℚ) : B11) * w ∈ R11 i₁
          rw [← show ((p : ℚ) : B11) * x = w from hwx, ← mul_assoc, hpinv_mul_p, one_mul]
          exact hx
        have hL'_mul : ∀ r ∈ O1, ∀ z ∈ L', r * z ∈ L' := by
          rintro r hr _ ⟨w, hw, rfl⟩
          refine ⟨r * w, idealProd11_mul_left φ₁ hL_mul 𝔮 r hr w hw, ?_⟩
          change (((p : ℚ)⁻¹ : ℚ) : B11) * (r * w) = r * ((((p : ℚ)⁻¹ : ℚ) : B11) * w)
          ext <;> simp <;> ring
        have hL'_K : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L', z * φ₁ (α : _) ∈ L' := by
          rintro α _ ⟨w, hw, rfl⟩
          refine ⟨w * φ₁ (α : _), idealProd11_mul_K φ₁ L 𝔮 α w hw, ?_⟩
          change (((p : ℚ)⁻¹ : ℚ) : B11) * (w * φ₁ (α : _)) =
            ((((p : ℚ)⁻¹ : ℚ) : B11) * w) * φ₁ (α : _)
          rw [mul_assoc]
        have hL'_𝔭 : idealProd11 φ₁ L' 𝔭 = L := by
          rw [show L' = (idealProd11 φ₁ L 𝔮).map (AddMonoidHom.mulLeft (((p : ℚ)⁻¹ : ℚ) : B11)) from rfl,
            idealProd11_map_mulLeft, idealProd11_mul_ideal, mul_comm 𝔮 𝔭, ← h𝔮_eq,
            idealProd11_span_int φ₁ L hL_K p, AddSubgroup.map_map]
          ext z; simp only [AddSubgroup.mem_map, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft]
          have hcancel : ∀ w : B11, (((p : ℚ)⁻¹ : ℚ) : B11) * ((((p : ℤ) : ℚ) : B11) * w) = w := fun w ↦ by
            rw [← mul_assoc]; simp only [Int.cast_natCast, hpinv_mul_p, one_mul]
          constructor
          · rintro ⟨w, hw, rfl⟩; rwa [hcancel]
          · intro hz; exact ⟨z, hz, hcancel z⟩
        have hL_le_L' : L ≤ L' := by
          rw [← hL'_𝔭]; exact idealProd11_le φ₁ hL'_K 𝔭
        have hL'_ne : L' ≠ ⊥ := fun hbot ↦ hL_ne (le_bot_iff.mp (hL_le_L'.trans hbot.le))
        have hL_ne_L' : L ≠ L' := by
          intro hEq
          have hstab : ∀ α ∈ 𝔮, ∀ z ∈ L, z * ((p : ℚ)⁻¹ • φ₁ (α : _)) ∈ L := by
            intro α hα z hz
            rw [hEq]
            refine ⟨z * φ₁ (α : _), AddSubgroup.subset_closure ⟨z, hz, α, hα, rfl⟩, ?_⟩
            change (((p : ℚ)⁻¹ : ℚ) : B11) * (z * φ₁ (α : _)) = z * ((p : ℚ)⁻¹ • φ₁ (α : _))
            ext <;> simp
          have h𝔮_le_span : 𝔮 ≤ Ideal.span {((p : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
            intro α hα
            rw [Ideal.mem_span_singleton]
            have hφ_int : IsIntegral ℤ (φ₁ ((p : ℚ)⁻¹ • (α : QuadraticAlgebra ℚ (D : ℚ) 0))) := by
              rw [map_smul]
              exact isIntegral_of_right_mul_O1_leftIdeal (hL_le.trans (R11_le_O1 i₁)) hL_mul hL_ne
                (hstab α hα)
            have hint : IsIntegral ℤ ((p : ℚ)⁻¹ • (α : QuadraticAlgebra ℚ (D : ℚ) 0)) := by
              obtain ⟨P, hP_mon, hP_ev⟩ := hφ_int
              refine ⟨P, hP_mon, ?_⟩
              apply RingHom.injective φ₁.toRingHom
              rw [map_zero, ← hP_ev]
              have heq : φ₁.toRingHom.comp (algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0)) =
                  algebraMap ℤ B11 := by ext1; simp
              rw [← heq]
              exact Polynomial.hom_eval₂ P (algebraMap ℤ _) φ₁.toRingHom _
            refine ⟨⟨(p : ℚ)⁻¹ • (α : QuadraticAlgebra ℚ (D : ℚ) 0), hint⟩, ?_⟩
            ext1
            change (α : QuadraticAlgebra ℚ (D : ℚ) 0) =
              ((p : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) * ((p : ℚ)⁻¹ • (α : QuadraticAlgebra ℚ (D : ℚ) 0))
            rw [Algebra.mul_smul_comm]
            have : ((p : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) = (p : ℚ) • (1 : QuadraticAlgebra ℚ (D : ℚ) 0) := by
              ext <;> simp
            rw [this, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hp_q0, one_smul]
          have h𝔮_eq_mul : 𝔭 * 𝔮 = ⊤ * 𝔮 := by
            rw [Ideal.top_mul]
            exact le_antisymm Ideal.mul_le_right (h𝔮_eq ▸ h𝔮_le_span)
          exact h𝔭_top (mul_right_cancel₀ h𝔮_ne h𝔮_eq_mul)
        have hlt : L'.relIndex (R11 i₁) < n := by
          have hmul := AddSubgroup.relIndex_mul_relIndex L L' (R11 i₁) hL_le_L' hL'_le
          rw [hn] at hmul
          have hpos' : 0 < L'.relIndex (R11 i₁) :=
            relIndex_pos_of_ne_bot_11 i₁ hL'_le hL'_mul hL'_ne
          have hgt1 : 1 < L.relIndex L' := by
            have hpos1 : 0 < L.relIndex L' :=
              Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul; omega
            have hne1 : L.relIndex L' ≠ 1 := by
              intro h1
              apply hL_ne_L'
              have htop : L.addSubgroupOf L' = ⊤ := AddSubgroup.index_eq_one.mp h1
              refine le_antisymm hL_le_L' fun x hx ↦ ?_
              have hx' : (⟨x, hx⟩ : L') ∈ L.addSubgroupOf L' := htop ▸ AddSubgroup.mem_top _
              exact hx'
            omega
          nlinarith
        obtain ⟨k, 𝔞, h𝔞_ne, hL'_eq⟩ := ih (L'.relIndex (R11 i₁)) hlt L' rfl hL'_le hL'_mul hL'_K hL'_ne
        refine ⟨k, 𝔞 * 𝔭, mul_ne_zero h𝔞_ne h𝔭_ne, ?_⟩
        rw [← hL'_𝔭, hL'_eq, idealProd11_map_mulLeft, idealProd11_mul_ideal]

/-! ### `X11 D`: Optimal embeddings modulo `(O11 i)ˣ` and the `Cl(K)`-action -/

private lemma invB11_ne_zero {x : B11} (hx : x ≠ 0) : invB11 x ≠ 0 := by
  intro h0
  have := mul_invB11 hx
  rw [h0, mul_zero] at this
  exact one_ne_zero this.symm

private lemma R11_map_mulRight_eq_iff {i₁ i₂ : Bool} {g₁ g₂ : B11} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    (heq : (R11 i₁).map (AddMonoidHom.mulRight g₁) = (R11 i₂).map (AddMonoidHom.mulRight g₂)) :
    i₁ = i₂ ∧ ∃ u : (O11 i₁)ˣ, g₁ = (u.1 : B11) * g₂ := by
  set g := g₂ * invB11 g₁
  have hg : g ≠ 0 := by
    intro h0
    have := congrArg (· * g₁) h0
    simp only [g, mul_assoc, invB11_mul hg₁, mul_one, zero_mul] at this
    exact hg₂ this
  have hR : (R11 i₂).map (AddMonoidHom.mulRight g) = R11 i₁ := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩
      have hmem : x * g₂ ∈ (R11 i₁).map (AddMonoidHom.mulRight g₁) := heq.symm ▸ ⟨x, hx, rfl⟩
      rcases hmem with ⟨w, hw, hwg⟩
      change x * (g₂ * invB11 g₁) ∈ R11 i₁
      rw [← mul_assoc, ← show w * g₁ = x * g₂ from hwg, mul_assoc, mul_invB11 hg₁, mul_one]
      exact hw
    · intro hz
      have hmem : z * g₁ ∈ (R11 i₂).map (AddMonoidHom.mulRight g₂) := heq ▸ ⟨z, hz, rfl⟩
      rcases hmem with ⟨x, hx, hxg⟩
      refine ⟨x, hx, ?_⟩
      change x * (g₂ * invB11 g₁) = z
      rw [← mul_assoc, show x * g₂ = z * g₁ from hxg, mul_assoc, mul_invB11 hg₁, mul_one]
  have hO_iff : ∀ y : B11, y ∈ O11 i₁ ↔ conjB11 hg y ∈ O11 i₂ := by
    intro y
    rw [← mul_mem_R11_iff i₁, ← mul_mem_R11_iff i₂]
    constructor
    · intro hy a ha
      have ha1 : a * g ∈ R11 i₁ := hR ▸ ⟨a, ha, rfl⟩
      have h1 : (a * g) * y ∈ R11 i₁ := hy (a * g) ha1
      rw [← hR] at h1
      rcases h1 with ⟨b, hb, hbg⟩
      have heq_b : a * conjB11 hg y = b := by
        change a * (g * y * invB11 g) = b
        calc a * (g * y * invB11 g) = (a * g * y) * invB11 g := by simp only [mul_assoc]
          _ = (b * g) * invB11 g := by rw [← show b * g = a * g * y from hbg]
          _ = b := by rw [mul_assoc, mul_invB11 hg, mul_one]
      rwa [heq_b]
    · intro hy x hx
      rw [← hR] at hx
      rcases hx with ⟨a, ha, hax⟩
      have h1 : a * conjB11 hg y ∈ R11 i₂ := hy a ha
      have h2 : (a * conjB11 hg y) * g ∈ R11 i₁ := hR ▸ ⟨_, h1, rfl⟩
      have heq_x : (a * conjB11 hg y) * g = x * y := by
        change a * (g * y * invB11 g) * g = x * y
        calc a * (g * y * invB11 g) * g = a * g * y * (invB11 g * g) := by simp only [mul_assoc]
          _ = (a * g) * y := by rw [invB11_mul hg, mul_one]
          _ = x * y := by rw [show a * g = x from hax]
      rwa [heq_x] at h2
  have hi : i₁ = i₂ := by
    -- `conjB11 hg` induces a ring equivalence `O11 i₁ ≃+* O11 i₂`, hence `Nat.card (O11 i₁)ˣ = Nat.card (O11 i₂)ˣ`
    let eR : O11 i₁ ≃+* O11 i₂ :=
      { toFun := fun ⟨y, hy⟩ ↦ ⟨conjB11 hg y, (hO_iff y).mp hy⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨(conjB11 hg).symm y, (hO_iff _).mpr (by simpa using hy)⟩
        left_inv := fun ⟨y, _⟩ ↦ by ext1; exact (conjB11 hg).symm_apply_apply y
        right_inv := fun ⟨y, _⟩ ↦ by ext1; exact (conjB11 hg).apply_symm_apply y
        map_mul' := fun a b ↦ by ext1; exact map_mul (conjB11 hg) a.1 b.1
        map_add' := fun a b ↦ by ext1; exact map_add (conjB11 hg) a.1 b.1 }
    have hcard : Nat.card (O11 i₁)ˣ = Nat.card (O11 i₂)ˣ :=
      Nat.card_congr (Units.mapEquiv eR.toMulEquiv).toEquiv
    cases i₁ <;> cases i₂
    · rfl
    · change Nat.card O1ˣ = Nat.card O2ˣ at hcard; rw [card_units_O1, card_units_O2] at hcard; omega
    · change Nat.card O2ˣ = Nat.card O1ˣ at hcard; rw [card_units_O1, card_units_O2] at hcard; omega
    · rfl
  subst hi
  have hg_mem : g ∈ O11 i₁ := (mul_mem_R11_iff i₁ g).mp (fun a ha ↦ hR ▸ ⟨a, ha, rfl⟩)
  have hginv_mem : invB11 g ∈ O11 i₁ := by
    rw [← mul_mem_R11_iff i₁]
    intro a ha
    rw [← hR] at ha
    rcases ha with ⟨b, hb, hba⟩
    have heq_b : a * invB11 g = b := by
      rw [← show b * g = a from hba, mul_assoc, mul_invB11 hg, mul_one]
    rwa [heq_b]
  let u : (O11 i₁)ˣ :=
    { val := ⟨invB11 g, hginv_mem⟩
      inv := ⟨g, hg_mem⟩
      val_inv := by ext1; exact invB11_mul hg
      inv_val := by ext1; exact mul_invB11 hg }
  refine ⟨rfl, u, ?_⟩
  change g₁ = invB11 g * g₂
  have hinv_g : invB11 g = g₁ * invB11 g₂ := by
    calc invB11 g = invB11 g * ((g₂ * invB11 g₁) * (g₁ * invB11 g₂)) := by
          rw [mul_assoc g₂, ← mul_assoc (invB11 g₁), invB11_mul hg₁, one_mul, mul_invB11 hg₂, mul_one]
      _ = (invB11 g * g) * (g₁ * invB11 g₂) := by simp only [g, mul_assoc]
      _ = g₁ * invB11 g₂ := by rw [invB11_mul hg, one_mul]
  rw [hinv_g, mul_assoc, invB11_mul hg₂, mul_one]

/-- Optimal embeddings of `𝓞 K` into `O11 i` (represented by `φ : K →ₐ[ℚ] B11` with `φ (omegaD D) ∈ O11 i`). -/
private abbrev Emb11 (D : ℤ) (i : Bool) : Type :=
  { φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11 // φ (omegaD D) ∈ O11 i }

private abbrev Emb11Pair (D : ℤ) : Type := Σ i : Bool, Emb11 D i

private def embRel11 (D : ℤ) (x y : Emb11Pair D) : Prop :=
  x.1 = y.1 ∧ ∃ u : (O11 x.1)ˣ, ∀ z, y.2.1 z = (u.1 : B11) * x.2.1 z * invB11 (u.1 : B11)

private lemma unit_O11_ne_zero (i : Bool) (u : (O11 i)ˣ) : (u.1 : B11) ≠ 0 := by
  intro h0
  have h1 : ((u.1 : O11 i) * (u.inv : O11 i) : O11 i) = 1 := u.val_inv
  have h2 := congrArg Subtype.val h1
  change (u.1 : B11) * (u.inv : B11) = 1 at h2
  rw [h0, zero_mul] at h2
  exact zero_ne_one h2

private lemma invB11_unit_O11 (i : Bool) (u : (O11 i)ˣ) : invB11 (u.1 : B11) = (u.inv : B11) := by
  have hmul : (u.inv : B11) * (u.1 : B11) = 1 := congrArg Subtype.val u.inv_val
  calc invB11 (u.1 : B11) = ((u.inv : B11) * (u.1 : B11)) * invB11 (u.1 : B11) := by rw [hmul, one_mul]
    _ = (u.inv : B11) * ((u.1 : B11) * invB11 (u.1 : B11)) := mul_assoc _ _ _
    _ = (u.inv : B11) := by rw [mul_invB11 (unit_O11_ne_zero i u), mul_one]

private def embSetoid11 (D : ℤ) : Setoid (Emb11Pair D) where
  r := embRel11 D
  iseqv :=
    { refl := fun x ↦ ⟨rfl, 1, fun z ↦ by
        change x.2.1 z = (1 : B11) * x.2.1 z * invB11 (1 : B11)
        have h1 : invB11 (1 : B11) = 1 := by ext <;> simp [invB11, nrd]
        rw [h1, one_mul, mul_one]⟩
      symm := by
        rintro ⟨i₁, φ₁, hφ₁⟩ ⟨i₂, φ₂, hφ₂⟩ ⟨rfl, u, hu⟩
        refine ⟨rfl, u⁻¹, fun z ↦ ?_⟩
        have hz := hu z
        rw [invB11_unit_O11] at hz ⊢
        change φ₁ z = (u.inv : B11) * φ₂ z * (u.1 : B11)
        rw [hz]
        have h1 : (u.inv : B11) * (u.1 : B11) = 1 := congrArg Subtype.val u.inv_val
        symm
        calc (u.inv : B11) * ((u.1 : B11) * φ₁ z * (u.inv : B11)) * (u.1 : B11)
            = ((u.inv : B11) * (u.1 : B11)) * φ₁ z * ((u.inv : B11) * (u.1 : B11)) := by simp only [mul_assoc]
          _ = φ₁ z := by rw [h1, one_mul, mul_one]
      trans := by
        rintro ⟨i₁, φ₁, hφ₁⟩ ⟨i₂, φ₂, hφ₂⟩ ⟨i₃, φ₃, hφ₃⟩ ⟨rfl, u, hu⟩ ⟨rfl, v, hv⟩
        refine ⟨rfl, v * u, fun z ↦ ?_⟩
        rw [hv z, hu z, invB11_unit_O11, invB11_unit_O11, invB11_unit_O11]
        change (v.1 : B11) * ((u.1 : B11) * φ₁ z * (u.inv : B11)) * (v.inv : B11) =
          ((v.1 : B11) * (u.1 : B11)) * φ₁ z * ((u.inv : B11) * (v.inv : B11))
        simp only [mul_assoc] }

/-- The set of `(O11 i)ˣ`-conjugacy classes of optimal embeddings of `𝓞 K` into `O11 i` (`i ∈ {false, true}`). -/
private abbrev X11 (D : ℤ) : Type := Quotient (embSetoid11 D)

private def X11.ord {D : ℤ} : X11 D → Bool :=
  Quotient.lift (fun x ↦ x.1) (fun _ _ h ↦ h.1)

/-- The Atkin–Lehner / Frobenius involution `τ₁₁` on `X11 D` given by `j11`-conjugation. -/
private noncomputable def tau11 (D : ℤ) : X11 D → X11 D :=
  Quotient.lift
    (fun ⟨i, φ, hφ⟩ ↦ Quotient.mk (embSetoid11 D) ⟨i, j11Conj.toAlgHom.comp φ, by
      cases i; exact j11Conj_O1 hφ; exact j11Conj_O2 hφ⟩)
    (by
      rintro ⟨i₁, φ₁, hφ₁⟩ ⟨i₂, φ₂, hφ₂⟩ ⟨rfl, u, hu⟩
      apply Quotient.sound
      have hu_j : j11Conj (u.1 : B11) ∈ O11 i₁ := by
        cases i₁; exact j11Conj_O1 u.1.2; exact j11Conj_O2 u.1.2
      have huinv_j : j11Conj (u.inv : B11) ∈ O11 i₁ := by
        cases i₁; exact j11Conj_O1 u.inv.2; exact j11Conj_O2 u.inv.2
      let uj : (O11 i₁)ˣ :=
        { val := ⟨j11Conj (u.1 : B11), hu_j⟩
          inv := ⟨j11Conj (u.inv : B11), huinv_j⟩
          val_inv := by
            ext1; change j11Conj (u.1 : B11) * j11Conj (u.inv : B11) = 1
            rw [← map_mul, show (u.1 : B11) * (u.inv : B11) = 1 from congrArg Subtype.val u.val_inv, map_one]
          inv_val := by
            ext1; change j11Conj (u.inv : B11) * j11Conj (u.1 : B11) = 1
            rw [← map_mul, show (u.inv : B11) * (u.1 : B11) = 1 from congrArg Subtype.val u.inv_val, map_one] }
      refine ⟨rfl, uj, fun z ↦ ?_⟩
      change j11Conj (φ₂ z) = j11Conj (u.1 : B11) * j11Conj (φ₁ z) * invB11 (uj.1 : B11)
      rw [invB11_unit_O11, hu z, invB11_unit_O11]
      change j11Conj ((u.1 : B11) * φ₁ z * (u.inv : B11)) =
        j11Conj (u.1 : B11) * j11Conj (φ₁ z) * j11Conj (u.inv : B11)
      rw [map_mul, map_mul])

private lemma j11Conj_invol (x : B11) : j11Conj (j11Conj x) = x := by
  change (-1 / 11 : ℚ) • (j11 * ((-1 / 11 : ℚ) • (j11 * x * j11)) * j11) = x
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
  have hsq : j11 * j11 = (-11 : ℚ) • (1 : B11) := by rw [j11_sq]; ext <;> simp
  calc (-1 / 11 * (-1 / 11) : ℚ) • (j11 * (j11 * x * j11) * j11)
      = (1 / 121 : ℚ) • ((j11 * j11) * x * (j11 * j11)) := by
          simp only [mul_assoc]; congr 1; norm_num
    _ = x := by
          rw [hsq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, smul_smul,
            smul_smul]
          norm_num

private lemma tau11_invol (D : ℤ) (x : X11 D) : tau11 D (tau11 D x) = x := by
  induction x using Quotient.ind with
  | _ x =>
    rcases x with ⟨i, φ, hφ⟩
    dsimp only [tau11]
    apply Quotient.sound
    refine ⟨rfl, 1, fun z ↦ ?_⟩
    have h1 : invB11 (1 : B11) = 1 := by ext <;> simp [invB11, nrd]
    simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
      Units.val_one, OneMemClass.coe_one, h1, one_mul, mul_one, j11Conj_invol]

private lemma tau11_ord (D : ℤ) (x : X11 D) : (tau11 D x).ord = x.ord := by
  induction x using Quotient.ind with
  | _ x => rfl

/-- Complex conjugation on `QuadraticAlgebra ℚ (D : ℚ) 0`. -/
private def conjK (D : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] QuadraticAlgebra ℚ (D : ℚ) 0 where
  toFun z := ⟨z.re, -z.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' a b := by ext <;> simp; ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp; ring
  commutes' r := by ext <;> simp

private lemma conjK_omegaD (D : ℤ) : conjK D (omegaD D) = (D : QuadraticAlgebra ℚ (D : ℚ) 0) - omegaD D := by
  ext <;> simp [conjK, omegaD]; ring

/-- Complex conjugation `φ ↦ φ ∘ conjK` on `X11 D`. -/
private noncomputable def conjX11 (D : ℤ) : X11 D → X11 D :=
  Quotient.lift
    (fun ⟨i, φ, hφ⟩ ↦ Quotient.mk (embSetoid11 D) ⟨i, φ.comp (conjK D), by
      change φ (conjK D (omegaD D)) ∈ O11 i
      rw [conjK_omegaD, map_sub, map_intCast]
      exact (O11 i).sub_mem (intCast_mem (O11 i) D) hφ⟩)
    (by
      rintro ⟨i₁, φ₁, hφ₁⟩ ⟨i₂, φ₂, hφ₂⟩ ⟨rfl, u, hu⟩
      apply Quotient.sound
      exact ⟨rfl, u, fun z ↦ hu (conjK D z)⟩)

private lemma conjX11_invol (D : ℤ) (x : X11 D) : conjX11 D (conjX11 D x) = x := by
  induction x using Quotient.ind with
  | _ x =>
    rcases x with ⟨i, φ, hφ⟩
    apply Quotient.sound
    refine ⟨rfl, 1, fun z ↦ ?_⟩
    have h1 : invB11 (1 : B11) = 1 := by ext <;> simp [invB11, nrd]
    change φ z = (1 : B11) * φ (conjK D (conjK D z)) * invB11 (1 : B11)
    have hcc : conjK D (conjK D z) = z := by ext <;> simp [conjK]
    rw [h1, hcc, one_mul, mul_one]

private lemma conjX11_ord (D : ℤ) (x : X11 D) : (conjX11 D x).ord = x.ord := by
  induction x using Quotient.ind with
  | _ x => rfl

/-- Given a nonzero ideal `𝔞` of `𝓞 K` and `(i, φ)`, `idealProd11 φ (R11 i) 𝔞` is equal to
`(R11 j).map (AddMonoidHom.mulRight g)` for some `j : Bool` and `g ≠ 0`. -/
private lemma idealProd11_rep {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (i : Bool) (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11) (hφ : φ (omegaD D) ∈ O11 i)
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥) :
    ∃ (j : Bool) (g : B11) (hg : g ≠ 0),
      idealProd11 φ (R11 i) 𝔞 = (R11 j).map (AddMonoidHom.mulRight g) ∧
        (conjB11 hg).toAlgHom.comp φ (omegaD D) ∈ O11 j := by
  have hL_le_R : idealProd11 φ (R11 i) 𝔞 ≤ R11 i :=
    idealProd11_le φ (fun α z hz ↦ (mul_mem_R11_iff i _).mpr (algHom_mem_O11 hD_neg hD_fund i φ hφ α) z hz) 𝔞
  have hL_le : idealProd11 φ (R11 i) 𝔞 ≤ O1.toAddSubgroup := hL_le_R.trans (R11_le_O1 i)
  have hL_mul : ∀ r ∈ O1, ∀ z ∈ idealProd11 φ (R11 i) 𝔞, r * z ∈ idealProd11 φ (R11 i) 𝔞 :=
    idealProd11_mul_left φ (fun r hr z hz ↦ R11_mul_left_O1 i hr hz) 𝔞
  have hL_ne : idealProd11 φ (R11 i) 𝔞 ≠ ⊥ := by
    intro hbot
    obtain ⟨α, hα, hα0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔞
    have hR_ne : ∃ z ∈ R11 i, z ≠ 0 := by
      cases i
      · exact ⟨1, O1.one_mem, one_ne_zero⟩
      · refine ⟨ofCoord basisI12_11 ![1, 0, 0, 0], ⟨![1, 0, 0, 0], rfl⟩, ?_⟩
        intro h0
        have := congrArg QuaternionAlgebra.re h0
        simp [ofCoord_I12_11] at this
    obtain ⟨z, hz, hz0⟩ := hR_ne
    have hmem : z * φ (α : _) ∈ idealProd11 φ (R11 i) 𝔞 :=
      AddSubgroup.subset_closure ⟨z, hz, α, hα, rfl⟩
    rw [hbot, AddSubgroup.mem_bot] at hmem
    have hφα0 : φ (α : _) ≠ 0 := by
      intro h0
      have hα_val : (α : QuadraticAlgebra ℚ (D : ℚ) 0) = 0 :=
        RingHom.injective φ.toRingHom (h0.trans (map_zero φ).symm)
      exact hα0 (Subtype.ext hα_val)
    have hmul0 : z = 0 := by
      have := congrArg (· * invB11 (φ (α : _))) hmem
      simp only [mul_assoc, mul_invB11 hφα0, mul_one, zero_mul] at this
      exact this
    exact hz0 hmul0
  have hstep : ∀ (j : Bool) (g : B11) (hg : g ≠ 0),
      idealProd11 φ (R11 i) 𝔞 = (R11 j).map (AddMonoidHom.mulRight g) →
      (conjB11 hg).toAlgHom.comp φ (omegaD D) ∈ O11 j := by
    intro j g hg hEq
    rw [← mul_mem_R11_iff j]
    intro a ha
    have hag : a * g ∈ idealProd11 φ (R11 i) 𝔞 := hEq ▸ ⟨a, ha, rfl⟩
    have hagw : (a * g) * φ (omegaD D) ∈ idealProd11 φ (R11 i) 𝔞 :=
      idealProd11_mul_K φ (R11 i) 𝔞 ⟨omegaD D, omegaD_isIntegral hD_fund⟩ _ hag
    rw [hEq] at hagw
    rcases hagw with ⟨b, hb, hbg⟩
    have heq : a * ((conjB11 hg).toAlgHom.comp φ (omegaD D)) = b := by
      change a * (g * φ (omegaD D) * invB11 g) = b
      calc a * (g * φ (omegaD D) * invB11 g) = (a * g * φ (omegaD D)) * invB11 g := by simp only [mul_assoc]
        _ = (b * g) * invB11 g := by rw [← show b * g = a * g * φ (omegaD D) from hbg]
        _ = b := by rw [mul_assoc, mul_invB11 hg, mul_one]
    rwa [heq]
  rcases leftIdeal_O1_two_classes _ hL_le hL_mul hL_ne with ⟨g, hg, hEq⟩ | ⟨g, hg, hEq⟩
  · exact ⟨false, g, hg, hEq, hstep false g hg hEq⟩
  · exact ⟨true, g, hg, hEq, hstep true g hg hEq⟩

private lemma idealProd11_span_singleton {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    (L : AddSubgroup B11) (hLK : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L, z * φ (α : _) ∈ L)
    (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
    idealProd11 φ L (Ideal.span {α}) = L.map (AddMonoidHom.mulRight (φ (α : _))) := by
  refine le_antisymm ?_ ?_
  · rw [idealProd11, AddSubgroup.closure_le]
    rintro _ ⟨z, hz, β, hβ, rfl⟩
    rw [Ideal.mem_span_singleton] at hβ
    obtain ⟨γ, rfl⟩ := hβ
    refine ⟨z * φ (γ : _), hLK γ z hz, ?_⟩
    change (z * φ (γ : _)) * φ (α : _) = z * φ (((α * γ : 𝓞 _) : _))
    have hcoe : (((α * γ : 𝓞 _) : QuadraticAlgebra ℚ (D : ℚ) 0)) = (γ : _) * (α : _) := by
      push_cast; ring
    rw [hcoe, map_mul, mul_assoc]
  · rintro _ ⟨z, hz, rfl⟩
    exact AddSubgroup.subset_closure ⟨z, hz, α, Ideal.subset_span rfl, rfl⟩

private lemma idealProd11_conjB11 {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    (L : AddSubgroup B11) (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))
    {g : B11} (hg : g ≠ 0) :
    idealProd11 ((conjB11 hg).toAlgHom.comp φ) L 𝔞 =
      (idealProd11 φ (L.map (AddMonoidHom.mulRight g)) 𝔞).map (AddMonoidHom.mulRight (invB11 g)) := by
  refine le_antisymm ?_ ?_
  · rw [idealProd11, AddSubgroup.closure_le]
    rintro _ ⟨z, hz, α, hα, rfl⟩
    refine ⟨(z * g) * φ (α : _), AddSubgroup.subset_closure ⟨z * g, ⟨z, hz, rfl⟩, α, hα, rfl⟩, ?_⟩
    change z * g * φ (α : _) * invB11 g = z * (g * φ (α : _) * invB11 g)
    simp only [mul_assoc]
  · rintro _ ⟨w, hw, rfl⟩
    induction hw using AddSubgroup.closure_induction with
    | mem _ h =>
      rcases h with ⟨_, ⟨z, hz, rfl⟩, α, hα, rfl⟩
      refine AddSubgroup.subset_closure ⟨z, hz, α, hα, ?_⟩
      change z * g * φ (α : _) * invB11 g = z * (g * φ (α : _) * invB11 g)
      simp only [mul_assoc]
    | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact AddSubgroup.add_mem _ hx hy
    | neg x _ hx => rw [map_neg]; exact AddSubgroup.neg_mem _ hx

private lemma idealProd11_rep_sigma {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (i : Bool) (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11) (hφ : φ (omegaD D) ∈ O11 i)
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥) :
    ∃ p : Σ _j : Bool, { g : B11 // g ≠ 0 },
      idealProd11 φ (R11 i) 𝔞 = (R11 p.1).map (AddMonoidHom.mulRight p.2.1) ∧
        (conjB11 p.2.2).toAlgHom.comp φ (omegaD D) ∈ O11 p.1 := by
  obtain ⟨j, g, hg, hEq, hφ'⟩ := idealProd11_rep hD_neg hD_fund i φ hφ 𝔞 h𝔞
  exact ⟨⟨j, g, hg⟩, hEq, hφ'⟩

private noncomputable def idealAct11Raw {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥)
    (x : Emb11Pair D) : X11 D :=
  let p := Classical.choose (idealProd11_rep_sigma hD_neg hD_fund x.1 x.2.1 x.2.2 𝔞 h𝔞)
  let hp := Classical.choose_spec (idealProd11_rep_sigma hD_neg hD_fund x.1 x.2.1 x.2.2 𝔞 h𝔞)
  Quotient.mk (embSetoid11 D) ⟨p.1, (conjB11 p.2.2).toAlgHom.comp x.2.1, hp.2⟩

private lemma idealAct11Raw_eq_of_rep {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥)
    {i j : Bool} {φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11} (hφ : φ (omegaD D) ∈ O11 i)
    {g : B11} (hg : g ≠ 0)
    (hEq : idealProd11 φ (R11 i) 𝔞 = (R11 j).map (AddMonoidHom.mulRight g))
    (hφ' : (conjB11 hg).toAlgHom.comp φ (omegaD D) ∈ O11 j) :
    idealAct11Raw hD_neg hD_fund 𝔞 h𝔞 ⟨i, φ, hφ⟩ =
      Quotient.mk (embSetoid11 D) ⟨j, (conjB11 hg).toAlgHom.comp φ, hφ'⟩ := by
  set p := Classical.choose (idealProd11_rep_sigma hD_neg hD_fund i φ hφ 𝔞 h𝔞)
  have hp := Classical.choose_spec (idealProd11_rep_sigma hD_neg hD_fund i φ hφ 𝔞 h𝔞)
  obtain ⟨hj, u, hu⟩ := R11_map_mulRight_eq_iff p.2.2 hg (hp.1.symm.trans hEq)
  have hsound : Quotient.mk (embSetoid11 D) ⟨p.1, (conjB11 p.2.2).toAlgHom.comp φ, hp.2⟩ =
      Quotient.mk (embSetoid11 D) ⟨j, (conjB11 hg).toAlgHom.comp φ, hφ'⟩ := by
    apply Quotient.sound
    refine ⟨hj, u⁻¹, fun z ↦ ?_⟩
    change g * φ z * invB11 g = (u.inv : B11) * (p.2.1 * φ z * invB11 p.2.1) * invB11 (u.inv : B11)
    have hinv_uinv : invB11 (u.inv : B11) = (u.1 : B11) := invB11_unit_O11 p.1 u⁻¹
    have hgu : g = (u.inv : B11) * p.2.1 := by
      rw [hu, ← mul_assoc, show (u.inv : B11) * (u.1 : B11) = 1 from congrArg Subtype.val u.inv_val, one_mul]
    have hinv_g : invB11 g = invB11 p.2.1 * (u.1 : B11) := by
      calc invB11 g = invB11 g * (g * (invB11 p.2.1 * (u.1 : B11))) := by
            rw [hgu, mul_assoc (u.inv : B11), ← mul_assoc p.2.1, mul_invB11 p.2.2, one_mul,
              show (u.inv : B11) * (u.1 : B11) = 1 from congrArg Subtype.val u.inv_val, mul_one]
        _ = (invB11 g * g) * (invB11 p.2.1 * (u.1 : B11)) := by simp only [mul_assoc]
        _ = invB11 p.2.1 * (u.1 : B11) := by rw [invB11_mul hg, one_mul]
    rw [hinv_uinv, hinv_g, hgu]
    simp only [mul_assoc]
  exact hsound

private noncomputable def idealAct11 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥) : X11 D → X11 D :=
  Quotient.lift (idealAct11Raw hD_neg hD_fund 𝔞 h𝔞) (by
    rintro ⟨i₁, φ₁, hφ₁⟩ ⟨i₂, φ₂, hφ₂⟩ ⟨rfl, u, hu⟩
    have hu_ne : (u.1 : B11) ≠ 0 := unit_O11_ne_zero i₁ u
    have hφ₂_eq : φ₂ = (conjB11 hu_ne).toAlgHom.comp φ₁ := by
      apply AlgHom.ext; intro z; exact hu z
    obtain ⟨j, g, hg, hEq, hφ'⟩ := idealProd11_rep hD_neg hD_fund i₁ φ₁ hφ₁ 𝔞 h𝔞
    rw [idealAct11Raw_eq_of_rep hD_neg hD_fund 𝔞 h𝔞 hφ₁ hg hEq hφ']
    have hR_u : (R11 i₁).map (AddMonoidHom.mulRight (u.1 : B11)) = R11 i₁ := by
      ext z; constructor
      · rintro ⟨a, ha, rfl⟩; exact (mul_mem_R11_iff i₁ _).mpr u.1.2 a ha
      · intro hz
        refine ⟨z * (u.inv : B11), (mul_mem_R11_iff i₁ _).mpr u.inv.2 z hz, ?_⟩
        change z * (u.inv : B11) * (u.1 : B11) = z
        rw [mul_assoc, show (u.inv : B11) * (u.1 : B11) = 1 from congrArg Subtype.val u.inv_val, mul_one]
    have hg' : g * invB11 (u.1 : B11) ≠ 0 := by
      intro h0
      have := congrArg (· * (u.1 : B11)) h0
      simp only [mul_assoc, invB11_mul hu_ne, mul_one, zero_mul] at this
      exact hg this
    have hEq2 : idealProd11 φ₂ (R11 i₁) 𝔞 = (R11 j).map (AddMonoidHom.mulRight (g * invB11 (u.1 : B11))) := by
      rw [hφ₂_eq, idealProd11_conjB11, hR_u, hEq, AddSubgroup.map_map]
      congr 1; ext1 z; exact mul_assoc z g (invB11 (u.1 : B11))
    have hconj_eq : (conjB11 hg').toAlgHom.comp φ₂ = (conjB11 hg).toAlgHom.comp φ₁ := by
      apply AlgHom.ext; intro z
      rw [hφ₂_eq]
      change (g * invB11 (u.1 : B11)) * ((u.1 : B11) * φ₁ z * invB11 (u.1 : B11)) *
          invB11 (g * invB11 (u.1 : B11)) = g * φ₁ z * invB11 g
      have hinv : invB11 (g * invB11 (u.1 : B11)) = (u.1 : B11) * invB11 g := by
        calc invB11 (g * invB11 (u.1 : B11))
            = invB11 (g * invB11 (u.1 : B11)) * ((g * invB11 (u.1 : B11)) * ((u.1 : B11) * invB11 g)) := by
                rw [mul_assoc g, ← mul_assoc (invB11 (u.1 : B11)), invB11_mul hu_ne, one_mul,
                  mul_invB11 hg, mul_one]
          _ = (invB11 (g * invB11 (u.1 : B11)) * (g * invB11 (u.1 : B11))) * ((u.1 : B11) * invB11 g) := by
                simp only [mul_assoc]
          _ = (u.1 : B11) * invB11 g := by rw [invB11_mul hg', one_mul]
      rw [hinv]
      calc g * invB11 (u.1 : B11) * ((u.1 : B11) * φ₁ z * invB11 (u.1 : B11)) * ((u.1 : B11) * invB11 g)
          = g * (invB11 (u.1 : B11) * (u.1 : B11)) * φ₁ z * (invB11 (u.1 : B11) * (u.1 : B11)) * invB11 g := by
              simp only [mul_assoc]
        _ = g * φ₁ z * invB11 g := by rw [invB11_mul hu_ne, mul_one, mul_one]
    have hφ₂' : (conjB11 hg').toAlgHom.comp φ₂ (omegaD D) ∈ O11 j := by
      rw [hconj_eq]; exact hφ'
    rw [idealAct11Raw_eq_of_rep hD_neg hD_fund 𝔞 h𝔞 hφ₂ hg' hEq2 hφ₂']
    congr 1; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hconj_eq.symm)))

private lemma idealAct11_eq_of_rep {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥)
    {i j : Bool} {φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11} (hφ : φ (omegaD D) ∈ O11 i)
    {g : B11} (hg : g ≠ 0)
    (hEq : idealProd11 φ (R11 i) 𝔞 = (R11 j).map (AddMonoidHom.mulRight g))
    (hφ' : (conjB11 hg).toAlgHom.comp φ (omegaD D) ∈ O11 j) :
    idealAct11 hD_neg hD_fund 𝔞 h𝔞 (Quotient.mk (embSetoid11 D) ⟨i, φ, hφ⟩) =
      Quotient.mk (embSetoid11 D) ⟨j, (conjB11 hg).toAlgHom.comp φ, hφ'⟩ :=
  idealAct11Raw_eq_of_rep hD_neg hD_fund 𝔞 h𝔞 hφ hg hEq hφ'

private lemma idealAct11_top {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (x : X11 D) :
    idealAct11 hD_neg hD_fund ⊤ top_ne_bot x = x := by
  induction x using Quotient.ind with
  | _ x =>
    rcases x with ⟨i, φ, hφ⟩
    have hEq : idealProd11 φ (R11 i) ⊤ = (R11 i).map (AddMonoidHom.mulRight (1 : B11)) := by
      rw [idealProd11_top φ (fun α z hz ↦ (mul_mem_R11_iff i _).mpr (algHom_mem_O11 hD_neg hD_fund i φ hφ α) z hz)]
      ext z; simp [AddMonoidHom.coe_mulRight]
    have h1 : (conjB11 (one_ne_zero : (1 : B11) ≠ 0)).toAlgHom.comp φ = φ := by
      apply AlgHom.ext; intro z; change (1 : B11) * φ z * invB11 (1 : B11) = φ z
      have : invB11 (1 : B11) = 1 := by ext <;> simp [invB11, nrd]
      rw [this, one_mul, mul_one]
    rw [idealAct11_eq_of_rep hD_neg hD_fund ⊤ top_ne_bot hφ one_ne_zero hEq (by rw [h1]; exact hφ)]
    congr 1; exact Sigma.ext rfl (heq_of_eq (Subtype.ext h1))

private lemma idealAct11_mul {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 𝔟 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥) (x : X11 D) :
    idealAct11 hD_neg hD_fund (𝔞 * 𝔟) (mul_ne_zero h𝔞 h𝔟) x =
      idealAct11 hD_neg hD_fund 𝔟 h𝔟 (idealAct11 hD_neg hD_fund 𝔞 h𝔞 x) := by
  induction x using Quotient.ind with
  | _ x =>
    rcases x with ⟨i, φ, hφ⟩
    obtain ⟨j, g, hg, hEq1, hφ1⟩ := idealProd11_rep hD_neg hD_fund i φ hφ 𝔞 h𝔞
    set φ1 := (conjB11 hg).toAlgHom.comp φ
    obtain ⟨k, h, hh, hEq2, hφ2⟩ := idealProd11_rep hD_neg hD_fund j φ1 hφ1 𝔟 h𝔟
    rw [idealAct11_eq_of_rep hD_neg hD_fund 𝔞 h𝔞 hφ hg hEq1 hφ1,
      idealAct11_eq_of_rep hD_neg hD_fund 𝔟 h𝔟 hφ1 hh hEq2 hφ2]
    have hhg : h * g ≠ 0 := by
      intro h0
      have := congrArg (· * invB11 g) h0
      simp only [mul_assoc, mul_invB11 hg, mul_one, zero_mul] at this
      exact hh this
    have hEq12 : idealProd11 φ (R11 i) (𝔞 * 𝔟) = (R11 k).map (AddMonoidHom.mulRight (h * g)) := by
      rw [← idealProd11_mul_ideal, hEq1]
      have hmap : idealProd11 φ ((R11 j).map (AddMonoidHom.mulRight g)) 𝔟 =
          (idealProd11 φ1 (R11 j) 𝔟).map (AddMonoidHom.mulRight g) := by
        rw [show φ1 = (conjB11 hg).toAlgHom.comp φ from rfl, idealProd11_conjB11, AddSubgroup.map_map]
        ext z; simp only [AddSubgroup.mem_map, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulRight]
        constructor
        · intro hz; exact ⟨z, hz, by rw [mul_assoc, invB11_mul hg, mul_one]⟩
        · rintro ⟨w, hw, rfl⟩; rwa [mul_assoc, invB11_mul hg, mul_one]
      rw [hmap, hEq2, AddSubgroup.map_map]
      congr 1; ext1 z; exact mul_assoc z h g
    have hconj12 : (conjB11 hhg).toAlgHom.comp φ = (conjB11 hh).toAlgHom.comp φ1 := by
      apply AlgHom.ext; intro z
      change (h * g) * φ z * invB11 (h * g) = h * (g * φ z * invB11 g) * invB11 h
      have hinv : invB11 (h * g) = invB11 g * invB11 h := by
        calc invB11 (h * g) = invB11 (h * g) * ((h * g) * (invB11 g * invB11 h)) := by
              rw [mul_assoc h, ← mul_assoc g, mul_invB11 hg, one_mul, mul_invB11 hh, mul_one]
          _ = (invB11 (h * g) * (h * g)) * (invB11 g * invB11 h) := by simp only [mul_assoc]
          _ = invB11 g * invB11 h := by rw [invB11_mul hhg, one_mul]
      rw [hinv]; simp only [mul_assoc]
    rw [idealAct11_eq_of_rep hD_neg hD_fund (𝔞 * 𝔟) (mul_ne_zero h𝔞 h𝔟) hφ hhg hEq12 (by rw [hconj12]; exact hφ2)]
    congr 1; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hconj12))

private lemma idealAct11_span_singleton {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    {α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)} (hα : α ≠ 0) (x : X11 D) :
    idealAct11 hD_neg hD_fund (Ideal.span {α}) (mt Ideal.span_singleton_eq_bot.mp hα) x = x := by
  induction x using Quotient.ind with
  | _ x =>
    rcases x with ⟨i, φ, hφ⟩
    have hφα : φ (α : _) ≠ 0 := by
      intro h0
      exact hα (Subtype.ext (RingHom.injective φ.toRingHom (h0.trans (map_zero φ).symm)))
    have hEq : idealProd11 φ (R11 i) (Ideal.span {α}) = (R11 i).map (AddMonoidHom.mulRight (φ (α : _))) :=
      idealProd11_span_singleton φ (R11 i)
        (fun β z hz ↦ (mul_mem_R11_iff i _).mpr (algHom_mem_O11 hD_neg hD_fund i φ hφ β) z hz) α
    have hcomm : (conjB11 hφα).toAlgHom.comp φ = φ := by
      apply AlgHom.ext; intro z
      change φ (α : _) * φ z * invB11 (φ (α : _)) = φ z
      rw [← map_mul, mul_comm (α : QuadraticAlgebra ℚ (D : ℚ) 0) z, map_mul, mul_assoc, mul_invB11 hφα, mul_one]
    rw [idealAct11_eq_of_rep hD_neg hD_fund (Ideal.span {α}) (mt Ideal.span_singleton_eq_bot.mp hα)
      hφ hφα hEq (by rw [hcomm]; exact hφ)]
    congr 1; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hcomm))

private lemma idealAct11_tau11 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥) (x : X11 D) :
    tau11 D (idealAct11 hD_neg hD_fund 𝔞 h𝔞 x) = idealAct11 hD_neg hD_fund 𝔞 h𝔞 (tau11 D x) := by
  induction x using Quotient.ind with
  | _ x =>
    rcases x with ⟨i, φ, hφ⟩
    obtain ⟨j, g, hg, hEq, hφ'⟩ := idealProd11_rep hD_neg hD_fund i φ hφ 𝔞 h𝔞
    rw [idealAct11_eq_of_rep hD_neg hD_fund 𝔞 h𝔞 hφ hg hEq hφ']
    have hφj : j11Conj.toAlgHom.comp φ (omegaD D) ∈ O11 i := by
      cases i; exact j11Conj_O1 hφ; exact j11Conj_O2 hφ
    have hgj : j11Conj g ≠ 0 := by
      intro h0
      exact hg (by rw [← j11Conj_invol g, h0, map_zero])
    have hEq_j : idealProd11 (j11Conj.toAlgHom.comp φ) (R11 i) 𝔞 =
        (R11 j).map (AddMonoidHom.mulRight (j11Conj g)) := by
      have h1 : idealProd11 (j11Conj.toAlgHom.comp φ) (R11 i) 𝔞 =
          (idealProd11 φ (R11 i) 𝔞).map j11Conj.toAddMonoidHom := by
        refine le_antisymm ?_ ?_
        · rw [idealProd11, AddSubgroup.closure_le]
          rintro _ ⟨z, hz, α, hα, rfl⟩
          refine ⟨j11Conj z * φ (α : _), AddSubgroup.subset_closure ⟨j11Conj z, j11Conj_R11 i hz, α, hα, rfl⟩, ?_⟩
          change j11Conj (j11Conj z * φ (α : _)) = z * j11Conj (φ (α : _))
          rw [map_mul, j11Conj_invol]
        · rintro _ ⟨w, hw, rfl⟩
          induction hw using AddSubgroup.closure_induction with
          | mem _ h =>
            rcases h with ⟨z, hz, α, hα, rfl⟩
            refine AddSubgroup.subset_closure ⟨j11Conj z, j11Conj_R11 i hz, α, hα, ?_⟩
            change j11Conj (z * φ (α : _)) = j11Conj z * j11Conj (φ (α : _))
            exact map_mul j11Conj z (φ (α : _))
          | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
          | add a b _ _ ha hb => rw [map_add]; exact AddSubgroup.add_mem _ ha hb
          | neg a _ ha => rw [map_neg]; exact AddSubgroup.neg_mem _ ha
      rw [h1, hEq]
      ext z; constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        refine ⟨j11Conj a, j11Conj_R11 j ha, ?_⟩
        change j11Conj a * j11Conj g = j11Conj (a * g)
        exact (map_mul j11Conj a g).symm
      · rintro ⟨a, ha, rfl⟩
        refine ⟨j11Conj a * g, ⟨j11Conj a, j11Conj_R11 j ha, rfl⟩, ?_⟩
        change j11Conj (j11Conj a * g) = a * j11Conj g
        rw [map_mul, j11Conj_invol]
    have hconj_j : (conjB11 hgj).toAlgHom.comp (j11Conj.toAlgHom.comp φ) =
        j11Conj.toAlgHom.comp ((conjB11 hg).toAlgHom.comp φ) := by
      apply AlgHom.ext; intro z
      change j11Conj g * j11Conj (φ z) * invB11 (j11Conj g) = j11Conj (g * φ z * invB11 g)
      have hinv_j : invB11 (j11Conj g) = j11Conj (invB11 g) := by
        calc invB11 (j11Conj g) = invB11 (j11Conj g) * (j11Conj g * j11Conj (invB11 g)) := by
              rw [← map_mul, mul_invB11 hg, map_one, mul_one]
          _ = (invB11 (j11Conj g) * j11Conj g) * j11Conj (invB11 g) := by simp only [mul_assoc]
          _ = j11Conj (invB11 g) := by rw [invB11_mul hgj, one_mul]
      rw [hinv_j, map_mul, map_mul]
    have hφj' : (conjB11 hgj).toAlgHom.comp (j11Conj.toAlgHom.comp φ) (omegaD D) ∈ O11 j := by
      rw [hconj_j]; cases j; exact j11Conj_O1 hφ'; exact j11Conj_O2 hφ'
    change Quotient.mk (embSetoid11 D) ⟨j, j11Conj.toAlgHom.comp ((conjB11 hg).toAlgHom.comp φ), _⟩ =
      idealAct11 hD_neg hD_fund 𝔞 h𝔞 (Quotient.mk (embSetoid11 D) ⟨i, j11Conj.toAlgHom.comp φ, hφj⟩)
    rw [idealAct11_eq_of_rep hD_neg hD_fund 𝔞 h𝔞 hφj hgj hEq_j hφj']
    congr 1; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hconj_j.symm))

/-- The `Cl(K)`-action on `X11 D`. -/
private noncomputable def clKAct11 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (x : X11 D) : X11 D :=
  let 𝔞 := Classical.choose (ClassGroup.mk0_surjective A)
  idealAct11 hD_neg hD_fund 𝔞.1 (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2) x

private lemma clKAct11_mk0 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))) (x : X11 D) :
    clKAct11 hD_neg hD_fund (ClassGroup.mk0 𝔞) x =
      idealAct11 hD_neg hD_fund 𝔞.1 (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2) x := by
  dsimp only [clKAct11]
  set 𝔟 := Classical.choose (ClassGroup.mk0_surjective (ClassGroup.mk0 𝔞))
  have h𝔟_eq : ClassGroup.mk0 𝔟 = ClassGroup.mk0 𝔞 :=
    Classical.choose_spec (ClassGroup.mk0_surjective (ClassGroup.mk0 𝔞))
  rw [ClassGroup.mk0_eq_mk0_iff] at h𝔟_eq
  obtain ⟨a, b, ha, hb, hab⟩ := h𝔟_eq
  have h1 := idealAct11_mul hD_neg hD_fund (Ideal.span {a}) 𝔟.1
    (mt Ideal.span_singleton_eq_bot.mp ha) (mem_nonZeroDivisors_iff_ne_zero.mp 𝔟.2) x
  have h2 := idealAct11_mul hD_neg hD_fund (Ideal.span {b}) 𝔞.1
    (mt Ideal.span_singleton_eq_bot.mp hb) (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2) x
  rw [idealAct11_span_singleton hD_neg hD_fund ha] at h1
  rw [idealAct11_span_singleton hD_neg hD_fund hb] at h2
  have hEq : Ideal.span {a} * 𝔟.1 = Ideal.span {b} * 𝔞.1 := by
    simpa only [Ideal.submodule_span_eq] using hab
  rw [← h1, ← h2]
  congr 1

private lemma clKAct11_one {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (x : X11 D) :
    clKAct11 hD_neg hD_fund 1 x = x := by
  have h1 : (1 : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) = ClassGroup.mk0 1 :=
    (map_one ClassGroup.mk0).symm
  rw [h1, clKAct11_mk0]
  have htop : (1 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))).1 = ⊤ :=
    Ideal.one_eq_top
  convert idealAct11_top hD_neg hD_fund x using 2

private lemma clKAct11_mul {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (A B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (x : X11 D) :
    clKAct11 hD_neg hD_fund (A * B) x =
      clKAct11 hD_neg hD_fund B (clKAct11 hD_neg hD_fund A x) := by
  obtain ⟨𝔞, rfl⟩ := ClassGroup.mk0_surjective A
  obtain ⟨𝔟, rfl⟩ := ClassGroup.mk0_surjective B
  rw [← map_mul, clKAct11_mk0, clKAct11_mk0, clKAct11_mk0]
  exact idealAct11_mul hD_neg hD_fund 𝔞.1 𝔟.1
    (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2) (mem_nonZeroDivisors_iff_ne_zero.mp 𝔟.2) x

private lemma clKAct11_tau11 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (x : X11 D) :
    tau11 D (clKAct11 hD_neg hD_fund A x) = clKAct11 hD_neg hD_fund A (tau11 D x) := by
  obtain ⟨𝔞, rfl⟩ := ClassGroup.mk0_surjective A
  rw [clKAct11_mk0, clKAct11_mk0]
  exact idealAct11_tau11 hD_neg hD_fund 𝔞.1 (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2) x

private lemma idealProd11_eq_self_iff_top {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (i : Bool) (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11) (hφ : φ (omegaD D) ∈ O11 i)
    (𝔟 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔟 : 𝔟 ≠ ⊥)
    (heq : idealProd11 φ (R11 i) 𝔟 = R11 i) : 𝔟 = ⊤ := by
  by_contra hne
  obtain ⟨𝔭, h𝔭_max, h𝔟_le_𝔭⟩ := Ideal.exists_le_maximal 𝔟 hne
  have h𝔭_ne : 𝔭 ≠ ⊥ := fun hbot ↦ h𝔟 (le_bot_iff.mp (h𝔟_le_𝔭.trans hbot.le))
  have h𝔭_eq : idealProd11 φ (R11 i) 𝔭 = R11 i := by
    refine le_antisymm
      (idealProd11_le φ (fun α z hz ↦ (mul_mem_R11_iff i _).mpr (algHom_mem_O11 hD_neg hD_fund i φ hφ α) z hz) 𝔭)
      (?_)
    conv_lhs => rw [← heq]
    rw [idealProd11, AddSubgroup.closure_le]
    rintro _ ⟨z, hz, α, hα, rfl⟩
    exact AddSubgroup.subset_closure ⟨z, hz, α, h𝔟_le_𝔭 hα, rfl⟩
  -- Pick a nonzero integer `m ∈ 𝔭` (e.g. `m = norm(α)` for `0 ≠ α ∈ 𝔭`)
  obtain ⟨α, hα, hα0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔭_ne
  obtain ⟨a, b, hab⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund α.1).mp α.2
  have hconj_int : IsIntegral ℤ (conjK D α.1) := by
    rw [hab, map_add, map_mul, map_intCast, map_intCast, conjK_omegaD]
    exact IsIntegral.add (isIntegral_intCast a)
      (IsIntegral.mul (isIntegral_intCast b) (IsIntegral.sub (isIntegral_intCast D) (omegaD_isIntegral hD_fund)))
  let αbar : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) := ⟨conjK D α.1, hconj_int⟩
  have hprod_int : ∃ m : ℤ, m ≠ 0 ∧ (m : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) = α * αbar := by
    let c : ℤ := (D ^ 2 - D) / 4
    have hdvd4 : (4 : ℤ) ∣ D ^ 2 - D := by
      rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨_, _⟩ | ⟨_, _⟩
      · have : D = 4 * (D / 4) + 1 := by omega
        rw [this]; exact ⟨4 * (D / 4) ^ 2 + D / 4, by ring⟩
      · have : D = 4 * (D / 4) := by omega
        rw [this]; exact ⟨4 * (D / 4) ^ 2 - D / 4, by ring⟩
    have hc : (c : ℚ) = ((D : ℚ) ^ 2 - (D : ℚ)) / 4 := by
      have : (4 : ℤ) * c = D ^ 2 - D := Int.mul_ediv_cancel' hdvd4
      linarith [show (4 : ℚ) * (c : ℚ) = (D : ℚ) ^ 2 - (D : ℚ) by exact_mod_cast this]
    refine ⟨a ^ 2 + a * b * D + b ^ 2 * c, ?_, ?_⟩
    · intro h0
      have hre : (α.1 * conjK D α.1).re = ((a ^ 2 + a * b * D + b ^ 2 * c : ℤ) : ℚ) := by
        rw [hab]
        simp only [conjK, omegaD, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
          QuadraticAlgebra.im_add, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
          Int.cast_add, Int.cast_mul, Int.cast_pow, hc]
        ring
      have hnr : (α.1 * conjK D α.1).re = α.1.re ^ 2 - (D : ℚ) * α.1.im ^ 2 := by
        simp [conjK]; ring
      rw [h0, Int.cast_zero] at hre
      have hD_q : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
      have hsq : α.1.re ^ 2 + (-(D : ℚ)) * α.1.im ^ 2 = 0 := by linear_combination -hnr + hre
      have hre0 : α.1.re = 0 := by
        nlinarith [sq_nonneg α.1.re, sq_nonneg α.1.im, mul_nonneg (show 0 ≤ -(D : ℚ) by linarith) (sq_nonneg α.1.im)]
      have him0 : α.1.im = 0 := by
        have him_sq : α.1.im ^ 2 = 0 := by nlinarith [sq_nonneg α.1.re]
        exact sq_eq_zero_iff.mp him_sq
      exact hα0 (Subtype.ext (by change α.1 = 0; ext <;> simp [hre0, him0]))
    · ext1
      change ((a ^ 2 + a * b * D + b ^ 2 * c : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) = α.1 * conjK D α.1
      rw [hab]
      ext
      · rw [QuadraticAlgebra.re_intCast]
        simp only [conjK, omegaD, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
          QuadraticAlgebra.im_add, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
          Int.cast_add, Int.cast_mul, Int.cast_pow, hc]
        ring
      · simp only [QuadraticAlgebra.im_intCast, conjK, omegaD, AlgHom.coe_mk, RingHom.coe_mk,
          MonoidHom.coe_mk, OneHom.coe_mk, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
          QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_intCast]
        ring
  obtain ⟨m, hm0, hm_eq⟩ := hprod_int
  have hm_mem : (m : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := hm_eq ▸ Ideal.mul_mem_right αbar 𝔭 hα
  have hspan_le : Ideal.span {(m : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} ≤ 𝔭 :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm_mem)
  obtain ⟨𝔮, h𝔮_eq⟩ := Ideal.dvd_iff_le.mpr hspan_le
  have hm_ne_OK : (m : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ≠ 0 := by
    intro h0
    have hre := congrArg (fun x : 𝓞 _ ↦ (x : QuadraticAlgebra ℚ (D : ℚ) 0).re) h0
    simp at hre
    exact hm0 hre
  have h𝔮_ne : 𝔮 ≠ ⊥ := by
    intro hbot; rw [hbot, Ideal.mul_bot] at h𝔮_eq
    exact hm_ne_OK (Ideal.span_singleton_eq_bot.mp h𝔮_eq)
  -- `idealProd11 φ (R11 i) 𝔮 = idealProd11 φ (R11 i) (𝔭 * 𝔮) = m • R11 i`, so `(m⁻¹ • φ β) ∈ O11 i` for all `β ∈ 𝔮`
  have h𝔮_eq_m : idealProd11 φ (R11 i) 𝔮 = (R11 i).map (AddMonoidHom.mulLeft ((m : ℚ) : B11)) := by
    calc idealProd11 φ (R11 i) 𝔮
        = idealProd11 φ (idealProd11 φ (R11 i) 𝔭) 𝔮 := by rw [h𝔭_eq]
      _ = idealProd11 φ (R11 i) (𝔭 * 𝔮) := idealProd11_mul_ideal φ (R11 i) 𝔭 𝔮
      _ = idealProd11 φ (R11 i) (Ideal.span {(m : 𝓞 _)}) := by rw [← h𝔮_eq]
      _ = (R11 i).map (AddMonoidHom.mulLeft ((m : ℚ) : B11)) :=
            idealProd11_span_int φ (R11 i)
              (fun γ z hz ↦ (mul_mem_R11_iff i _).mpr (algHom_mem_O11 hD_neg hD_fund i φ hφ γ) z hz) m
  have hm_q0 : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm0
  have h𝔮_le_span : 𝔮 ≤ Ideal.span {(m : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
    intro β hβ
    rw [Ideal.mem_span_singleton]
    have hO11 : ((m : ℚ)⁻¹ • φ (β : _)) ∈ O11 i := by
      rw [← mul_mem_R11_iff i]
      intro a ha
      have hmem : a * φ (β : _) ∈ (R11 i).map (AddMonoidHom.mulLeft ((m : ℚ) : B11)) :=
        h𝔮_eq_m ▸ AddSubgroup.subset_closure ⟨a, ha, β, hβ, rfl⟩
      rcases hmem with ⟨b, hb, hmb⟩
      have heq : a * ((m : ℚ)⁻¹ • φ (β : _)) = b := by
        rw [Algebra.mul_smul_comm, ← show ((m : ℚ) : B11) * b = a * φ (β : _) from hmb]
        ext <;> simp [hm_q0]
      rwa [heq]
    have hφ_int : IsIntegral ℤ (φ ((m : ℚ)⁻¹ • (β : QuadraticAlgebra ℚ (D : ℚ) 0))) := by
      rw [map_smul]; exact isIntegral_O11 i hO11
    have hint : IsIntegral ℤ ((m : ℚ)⁻¹ • (β : QuadraticAlgebra ℚ (D : ℚ) 0)) := by
      obtain ⟨P, hP_mon, hP_ev⟩ := hφ_int
      refine ⟨P, hP_mon, ?_⟩
      apply RingHom.injective φ.toRingHom
      rw [map_zero, ← hP_ev]
      have heq : φ.toRingHom.comp (algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0)) = algebraMap ℤ B11 :=
        RingHom.ext_int _ _
      rw [← heq]
      exact Polynomial.hom_eval₂ P (algebraMap ℤ _) φ.toRingHom _
    refine ⟨⟨(m : ℚ)⁻¹ • (β : QuadraticAlgebra ℚ (D : ℚ) 0), hint⟩, ?_⟩
    ext1
    change (β : QuadraticAlgebra ℚ (D : ℚ) 0) =
      ((m : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) * ((m : ℚ)⁻¹ • (β : QuadraticAlgebra ℚ (D : ℚ) 0))
    rw [Algebra.mul_smul_comm]
    have : ((m : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) = (m : ℚ) • (1 : QuadraticAlgebra ℚ (D : ℚ) 0) := by
      ext <;> simp
    rw [this, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hm_q0, one_smul]
  have h𝔭_eq_top : 𝔭 = ⊤ :=
    mul_right_cancel₀ h𝔮_ne (by rw [Ideal.top_mul]; exact le_antisymm Ideal.mul_le_right (h𝔮_eq ▸ h𝔮_le_span))
  exact h𝔭_max.ne_top h𝔭_eq_top

private lemma clKAct11_free {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    {A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} {x : X11 D}
    (h : clKAct11 hD_neg hD_fund A x = x) : A = 1 := by
  obtain ⟨𝔞, rfl⟩ := ClassGroup.mk0_surjective A
  induction x using Quotient.ind with
  | _ x =>
    rcases x with ⟨i, φ, hφ⟩
    rw [clKAct11_mk0] at h
    have h𝔞_ne : 𝔞.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2
    obtain ⟨j, g, hg, hEq, hφ'⟩ := idealProd11_rep hD_neg hD_fund i φ hφ 𝔞.1 h𝔞_ne
    rw [idealAct11_eq_of_rep hD_neg hD_fund 𝔞.1 h𝔞_ne hφ hg hEq hφ'] at h
    have hrel := Quotient.exact h
    rcases hrel with ⟨rfl, u, hu⟩
    have hu_ne : (u.1 : B11) ≠ 0 := unit_O11_ne_zero j u
    -- `u.1 * g` commutes with `φ`, so `u.1 * g = φ α` for some `α ∈ K`
    have hcomm : ∀ z, (u.1 : B11) * g * φ z = φ z * ((u.1 : B11) * g) := by
      intro z
      have hz := hu z
      change φ z = (u.1 : B11) * (g * φ z * invB11 g) * invB11 (u.1 : B11) at hz
      calc (u.1 : B11) * g * φ z
          = (u.1 : B11) * (g * φ z * (invB11 g * g)) := by rw [invB11_mul hg, mul_one]; simp only [mul_assoc]
        _ = (u.1 : B11) * (g * φ z * invB11 g) * (invB11 (u.1 : B11) * (u.1 : B11)) * g := by
              rw [invB11_mul hu_ne, mul_one]; simp only [mul_assoc]
        _ = ((u.1 : B11) * (g * φ z * invB11 g) * invB11 (u.1 : B11)) * ((u.1 : B11) * g) := by
              simp only [mul_assoc]
        _ = φ z * ((u.1 : B11) * g) := by rw [← hz]
    obtain ⟨α, hα_eq⟩ := centralizer_K_in_B11 hD_neg φ (hcomm ⟨0, 1⟩)
    have hEq_α : idealProd11 φ (R11 j) 𝔞.1 = (R11 j).map (AddMonoidHom.mulRight (φ α)) := by
      rw [hEq, hα_eq]
      have hR_u : (R11 j).map (AddMonoidHom.mulRight (u.1 : B11)) = R11 j := by
        ext z; constructor
        · rintro ⟨a, ha, rfl⟩; exact (mul_mem_R11_iff j _).mpr u.1.2 a ha
        · intro hz
          refine ⟨z * (u.inv : B11), (mul_mem_R11_iff j _).mpr u.inv.2 z hz, ?_⟩
          change z * (u.inv : B11) * (u.1 : B11) = z
          rw [mul_assoc, show (u.inv : B11) * (u.1 : B11) = 1 from congrArg Subtype.val u.inv_val, mul_one]
      conv_lhs => rw [← hR_u]
      rw [AddSubgroup.map_map]
      congr 1; ext1 z; exact mul_assoc z (u.1 : B11) g
    have hφα_ne : φ α ≠ 0 := by
      rw [hα_eq]
      intro h0
      have := congrArg ((u.inv : B11) * ·) h0
      rw [← mul_assoc, show (u.inv : B11) * (u.1 : B11) = 1 from congrArg Subtype.val u.inv_val,
        one_mul, mul_zero] at this
      exact hg this
    have hα_ne : α ≠ 0 := fun h0 ↦ hφα_ne (h0 ▸ map_zero φ)
    -- `φ α ∈ O11 j`, so `α ∈ 𝓞 K`
    have hφα_O : φ α ∈ O11 j := by
      rw [← mul_mem_R11_iff j]
      intro a ha
      have hle := idealProd11_le φ
        (fun β z hz ↦ (mul_mem_R11_iff j _).mpr (algHom_mem_O11 hD_neg hD_fund j φ hφ β) z hz) 𝔞.1
      have hmem : a * φ α ∈ idealProd11 φ (R11 j) 𝔞.1 := by rw [hEq_α]; exact ⟨a, ha, rfl⟩
      exact hle hmem
    have hα_int : IsIntegral ℤ α := by
      obtain ⟨P, hP_mon, hP_ev⟩ := isIntegral_O11 j hφα_O
      refine ⟨P, hP_mon, ?_⟩
      apply RingHom.injective φ.toRingHom
      rw [map_zero, ← hP_ev]
      have heq : φ.toRingHom.comp (algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0)) = algebraMap ℤ B11 :=
        RingHom.ext_int _ _
      rw [← heq]
      exact Polynomial.hom_eval₂ P (algebraMap ℤ _) φ.toRingHom _
    let α₀ : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) := ⟨α, hα_int⟩
    have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ hα_ne (congrArg Subtype.val h0)
    -- `𝔞.1 ≤ Ideal.span {α₀}`
    have h𝔞_le : 𝔞.1 ≤ Ideal.span {α₀} := by
      intro β hβ
      rw [Ideal.mem_span_singleton]
      have hdiv_O : φ ((β : QuadraticAlgebra ℚ (D : ℚ) 0) * α⁻¹) ∈ O11 j := by
        rw [← mul_mem_R11_iff j]
        intro a ha
        have hmem : a * φ (β : _) ∈ (R11 j).map (AddMonoidHom.mulRight (φ α)) :=
          hEq_α ▸ AddSubgroup.subset_closure ⟨a, ha, β, hβ, rfl⟩
        rcases hmem with ⟨b, hb, hba⟩
        have heq : a * φ ((β : _) * α⁻¹) = b := by
          rw [map_mul, ← mul_assoc, ← show b * φ α = a * φ (β : _) from hba, mul_assoc,
            ← map_mul, mul_inv_cancel₀ hα_ne, map_one, mul_one]
        rwa [heq]
      have hdiv_int : IsIntegral ℤ ((β : QuadraticAlgebra ℚ (D : ℚ) 0) * α⁻¹) := by
        obtain ⟨P, hP_mon, hP_ev⟩ := isIntegral_O11 j hdiv_O
        refine ⟨P, hP_mon, ?_⟩
        apply RingHom.injective φ.toRingHom
        rw [map_zero, ← hP_ev]
        have heq : φ.toRingHom.comp (algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0)) = algebraMap ℤ B11 :=
          RingHom.ext_int _ _
        rw [← heq]
        exact Polynomial.hom_eval₂ P (algebraMap ℤ _) φ.toRingHom _
      refine ⟨⟨(β : _) * α⁻¹, hdiv_int⟩, ?_⟩
      ext1; change (β : QuadraticAlgebra ℚ (D : ℚ) 0) = α * ((β : _) * α⁻¹)
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ hα_ne, mul_one]
    obtain ⟨𝔟, h𝔟_eq⟩ := Ideal.dvd_iff_le.mpr h𝔞_le
    have h𝔟_ne : 𝔟 ≠ ⊥ := fun hbot ↦ h𝔞_ne (by rw [h𝔟_eq, hbot, Ideal.mul_bot])
    have h𝔟_prod : idealProd11 φ (R11 j) 𝔟 = R11 j := by
      have h1 : (idealProd11 φ (R11 j) 𝔟).map (AddMonoidHom.mulRight (φ α)) =
          (R11 j).map (AddMonoidHom.mulRight (φ α)) := by
        rw [← hEq_α, h𝔟_eq, mul_comm, ← idealProd11_mul_ideal,
          idealProd11_span_singleton φ _ (idealProd11_mul_K φ (R11 j) 𝔟) α₀]
        rfl
      ext z; constructor
      · intro hz
        have hmem : z * φ α ∈ (R11 j).map (AddMonoidHom.mulRight (φ α)) := h1 ▸ ⟨z, hz, rfl⟩
        rcases hmem with ⟨w, hw, hwz⟩
        have hzw : z = w := by
          have := congrArg (· * invB11 (φ α)) hwz
          simpa only [AddMonoidHom.coe_mulRight, mul_assoc, mul_invB11 hφα_ne, mul_one] using this.symm
        rwa [hzw]
      · intro hz
        have hmem : z * φ α ∈ (idealProd11 φ (R11 j) 𝔟).map (AddMonoidHom.mulRight (φ α)) :=
          h1.symm ▸ ⟨z, hz, rfl⟩
        rcases hmem with ⟨w, hw, hwz⟩
        have hzw : z = w := by
          have := congrArg (· * invB11 (φ α)) hwz
          simpa only [AddMonoidHom.coe_mulRight, mul_assoc, mul_invB11 hφα_ne, mul_one] using this.symm
        rwa [hzw]
    have h𝔟_top : 𝔟 = ⊤ := idealProd11_eq_self_iff_top hD_neg hD_fund j φ hφ 𝔟 h𝔟_ne h𝔟_prod
    have h𝔞_span : 𝔞.1 = Ideal.span {α₀} := by rw [h𝔟_eq, h𝔟_top, Ideal.mul_top]
    rw [ClassGroup.mk0_eq_one_iff]
    exact ⟨⟨α₀, by simpa only [Ideal.submodule_span_eq] using h𝔞_span⟩⟩

private lemma clKAct11_or_tau11_transitive {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (x₁ x₂ : X11 D) :
    ∃ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
      clKAct11 hD_neg hD_fund A x₁ = x₂ ∨ tau11 D (clKAct11 hD_neg hD_fund A x₁) = x₂ := by
  induction x₁ using Quotient.ind with
  | _ x₁ =>
    induction x₂ using Quotient.ind with
    | _ x₂ =>
      rcases x₁ with ⟨i₁, φ₁, hφ₁⟩
      rcases x₂ with ⟨i₂, φ₂, hφ₂⟩
      obtain ⟨g, hg, hφ₂_eq⟩ := exists_conj_of_algHom hD_neg φ₁ φ₂
      -- Choose `M : ℕ+` so `M • (R11 i₂ * g) ≤ R11 i₁`
      have hexM : ∃ M : ℕ, 0 < M ∧
          (R11 i₂).map (AddMonoidHom.mulRight ((M : ℚ) • g)) ≤ R11 i₁ := by
        let b : Fin 4 → B11 := fun k ↦ (coordR11Equiv i₂ (Pi.single k 1)).1 * g
        have hden : ∀ k : Fin 4, ∃ m : ℕ, 0 < m ∧ (m : ℚ) • b k ∈ R11 i₁ := by
          intro k
          let q := b k
          let d : ℕ := 2 * q.re.den * q.imI.den * q.imJ.den * q.imK.den
          have hd0 : 0 < d := by
            have := q.re.den_nz; have := q.imI.den_nz; have := q.imJ.den_nz; have := q.imK.den_nz
            positivity
          refine ⟨2 * d, by omega, ?_⟩
          have hmul : ∀ r : ℚ, (r.den : ℕ) ∣ d → ∃ z : ℤ, (2 : ℚ) * ((d : ℚ) * r) = 2 * (z : ℚ) := by
            intro r hr
            refine ⟨(d / r.den : ℕ) * r.num, ?_⟩
            have h1 : (r.den : ℚ) * r = r.num := by
              have hne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
              calc (r.den : ℚ) * r = (r.den : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) := by rw [Rat.num_div_den]
                _ = r.num := mul_div_cancel₀ _ hne
            have h2 : d = (d / r.den) * r.den := (Nat.div_mul_cancel hr).symm
            have h3 : (d : ℚ) * r = (((d / r.den : ℕ) : ℤ) * r.num : ℤ) := by
              conv_lhs => rw [h2]; simp [Nat.cast_mul, mul_assoc, h1]
              push_cast; rfl
            rw [h3]
          obtain ⟨z0, hz0⟩ := hmul q.re (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
          obtain ⟨z1, hz1⟩ := hmul q.imI (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
          obtain ⟨z2, hz2⟩ := hmul q.imJ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
          obtain ⟨z3, hz3⟩ := hmul q.imK (dvd_mul_left _ _)
          have h0 : (d : ℚ) * (b k).re = (z0 : ℚ) := by linarith [hz0]
          have h1 : (d : ℚ) * (b k).imI = (z1 : ℚ) := by linarith [hz1]
          have h2 : (d : ℚ) * (b k).imJ = (z2 : ℚ) := by linarith [hz2]
          have h3 : (d : ℚ) * (b k).imK = (z3 : ℚ) := by linarith [hz3]
          cases i₁
          · refine ⟨![2 * z0 - 2 * z2, 2 * z1 - 2 * z3, 4 * z2, 4 * z3], ?_⟩
            ext <;> simp [TauTrack.GrossZagier.ofCoord_O1, mul_assoc, h0, h1, h2, h3] <;> ring
          · refine ⟨![z0 + z2 + 2 * z3, -4 * z2, -4 * z3, z1 + 2 * z2 + z3], ?_⟩
            ext <;> simp [ofCoord_I12_11, mul_assoc, h0, h1, h2, h3] <;> ring
        choose m hm_pos hm_mem using hden
        let M : ℕ := m 0 * m 1 * m 2 * m 3
        have hM_pos : 0 < M := by have := hm_pos 0; have := hm_pos 1; have := hm_pos 2; have := hm_pos 3; positivity
        refine ⟨M, hM_pos, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have hx_sum : x = ∑ k : Fin 4, ((coordR11Equiv i₂).symm ⟨x, hx⟩ k : ℤ) •
            (coordR11Equiv i₂ (Pi.single k 1)).1 := by
          have h1 : (⟨x, hx⟩ : R11 i₂) =
              ∑ k : Fin 4, ((coordR11Equiv i₂).symm ⟨x, hx⟩ k : ℤ) • coordR11Equiv i₂ (Pi.single k 1) := by
            apply (coordR11Equiv i₂).symm.injective
            rw [map_sum]
            ext j
            simp [Finset.sum_apply, Pi.single_apply]
          exact congrArg Subtype.val h1
        change x * ((M : ℚ) • g) ∈ R11 i₁
        rw [hx_sum, Finset.sum_mul]
        refine (R11 i₁).sum_mem fun k _ ↦ ?_
        have hk_dvd : m k ∣ M := by
          fin_cases k
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
          · exact dvd_mul_left _ _
        obtain ⟨t, ht⟩ := hk_dvd
        have hterm : (((coordR11Equiv i₂).symm ⟨x, hx⟩ k : ℤ) • (coordR11Equiv i₂ (Pi.single k 1)).1) *
            ((M : ℚ) • g) = (((coordR11Equiv i₂).symm ⟨x, hx⟩ k * (t : ℤ)) : ℤ) • ((m k : ℚ) • b k) := by
          dsimp only [b]
          rw [ht, Nat.cast_mul, mul_comm (m k : ℚ) (t : ℚ)]
          ext <;> (simp; ring)
        rw [hterm]
        exact (R11 i₁).zsmul_mem (hm_mem k) _
      obtain ⟨M, hM_pos, hL_le⟩ := hexM
      set gM : B11 := (M : ℚ) • g
      have hgM : gM ≠ 0 := by
        intro h0
        have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
        exact hg (by simpa [gM, hMq] using congrArg ((M : ℚ)⁻¹ • ·) h0)
      let L : AddSubgroup B11 := (R11 i₂).map (AddMonoidHom.mulRight gM)
      have hL_mul : ∀ r ∈ O1, ∀ z ∈ L, r * z ∈ L := by
        rintro r hr _ ⟨a, ha, rfl⟩
        refine ⟨r * a, R11_mul_left_O1 i₂ hr ha, ?_⟩
        exact mul_assoc r a gM
      have hL_K : ∀ α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0), ∀ z ∈ L, z * φ₁ (α : _) ∈ L := by
        rintro α _ ⟨a, ha, rfl⟩
        refine ⟨a * φ₂ (α : _), (mul_mem_R11_iff i₂ _).mpr (algHom_mem_O11 hD_neg hD_fund i₂ φ₂ hφ₂ α) a ha, ?_⟩
        change (a * φ₂ (α : _)) * gM = (a * gM) * φ₁ (α : _)
        have hφ₂_gM : φ₂ (α : _) * gM = gM * φ₁ (α : _) := by
          rw [hφ₂_eq]
          change (g * φ₁ (α : _) * invB11 g) * ((M : ℚ) • g) = ((M : ℚ) • g) * φ₁ (α : _)
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc (g * φ₁ (α : _)),
            invB11_mul hg, mul_one]
        rw [mul_assoc, hφ₂_gM, ← mul_assoc]
      have hL_ne : L ≠ ⊥ := by
        intro hbot
        have hR_ne : ∃ a ∈ R11 i₂, a ≠ 0 := by
          cases i₂
          · exact ⟨1, O1.one_mem, one_ne_zero⟩
          · refine ⟨ofCoord basisI12_11 ![1, 0, 0, 0], ⟨![1, 0, 0, 0], rfl⟩, ?_⟩
            intro h0; have := congrArg QuaternionAlgebra.re h0; simp [ofCoord_I12_11] at this
        obtain ⟨a, ha, ha0⟩ := hR_ne
        have hmem : a * gM ∈ L := ⟨a, ha, rfl⟩
        rw [hbot, AddSubgroup.mem_bot] at hmem
        have := congrArg (· * invB11 gM) hmem
        rw [mul_assoc, mul_invB11 hgM, mul_one, zero_mul] at this
        exact ha0 this
      obtain ⟨k, 𝔞, h𝔞_ne, hL_fact⟩ :=
        exists_ideal_mul_j11_pow hD_neg hD_fund i₁ φ₁ hφ₁ hL_le hL_mul hL_K hL_ne
      let 𝔞0 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :=
        ⟨𝔞, mem_nonZeroDivisors_iff_ne_zero.mpr h𝔞_ne⟩
      refine ⟨ClassGroup.mk0 𝔞0, ?_⟩
      rw [clKAct11_mk0]
      have hj11_pow : ∀ q : ℕ, j11 ^ (2 * q) = (⟨(-11 : ℚ) ^ q, 0, 0, 0⟩ : B11) := by
        intro q
        induction q with
        | zero => ext <;> simp
        | succ q ih =>
          rw [Nat.mul_succ, pow_add, ih, pow_two, j11_sq, pow_succ]
          ext <;> simp
      rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · -- `k = q + q` is even: `clKAct11 [𝔞] x₁ = x₂`
        left
        have hk_eq : j11 ^ (q + q) = (⟨(-11 : ℚ) ^ q, 0, 0, 0⟩ : B11) := by
          rw [← two_mul]; exact hj11_pow q
        set c : ℚ := ((-11 : ℚ) ^ q)⁻¹
        have hc0 : c ≠ 0 := inv_ne_zero (pow_ne_zero q (by norm_num))
        have hc_mul : c * (-11 : ℚ) ^ q = 1 := inv_mul_cancel₀ (pow_ne_zero q (by norm_num))
        have hc_one : c • (⟨(-11 : ℚ) ^ q, 0, 0, 0⟩ : B11) = 1 := by ext <;> simp [hc_mul]
        set g' : B11 := c • gM
        have hg' : g' ≠ 0 := by
          intro h0
          exact hgM (by simpa [g', hc0] using congrArg (c⁻¹ • ·) h0)
        have hEq_a : idealProd11 φ₁ (R11 i₁) 𝔞 = (R11 i₂).map (AddMonoidHom.mulRight g') := by
          ext z; constructor
          · intro hz
            have hmem : j11 ^ (q + q) * z ∈ L := by
              change j11 ^ (q + q) * z ∈ (R11 i₂).map (AddMonoidHom.mulRight gM)
              rw [hL_fact]; exact ⟨z, hz, rfl⟩
            rcases hmem with ⟨a, ha, haz⟩
            refine ⟨a, ha, ?_⟩
            change a * (c • gM) = z
            rw [Algebra.mul_smul_comm, show a * gM = j11 ^ (q + q) * z from haz, hk_eq,
              ← Algebra.smul_mul_assoc, hc_one, one_mul]
          · rintro ⟨a, ha, rfl⟩
            have hmem : a * gM ∈ (idealProd11 φ₁ (R11 i₁) 𝔞).map (AddMonoidHom.mulLeft (j11 ^ (q + q))) :=
              hL_fact ▸ ⟨a, ha, rfl⟩
            rcases hmem with ⟨w, hw, hwz⟩
            have heq : a * g' = w := by
              change a * (c • gM) = w
              rw [Algebra.mul_smul_comm, ← show j11 ^ (q + q) * w = a * gM from hwz, hk_eq,
                ← Algebra.smul_mul_assoc, hc_one, one_mul]
            change a * g' ∈ idealProd11 φ₁ (R11 i₁) 𝔞
            rwa [heq]
        have hconj_eq : (conjB11 hg').toAlgHom.comp φ₁ = φ₂ := by
          apply AlgHom.ext; intro z
          change (c • ((M : ℚ) • g)) * φ₁ z * invB11 (c • ((M : ℚ) • g)) = φ₂ z
          rw [hφ₂_eq z]
          change (c • ((M : ℚ) • g)) * φ₁ z * invB11 (c • ((M : ℚ) • g)) = g * φ₁ z * invB11 g
          have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
          have hcm : c * (M : ℚ) ≠ 0 := mul_ne_zero hc0 hMq
          have hinv : invB11 (c • ((M : ℚ) • g)) = (c * (M : ℚ))⁻¹ • invB11 g := by
            calc invB11 (c • ((M : ℚ) • g))
                = invB11 (c • ((M : ℚ) • g)) * ((c • ((M : ℚ) • g)) * ((c * (M : ℚ))⁻¹ • invB11 g)) := by
                    rw [smul_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
                      inv_mul_cancel₀ hcm, one_smul, mul_invB11 hg, mul_one]
              _ = (invB11 (c • ((M : ℚ) • g)) * (c • ((M : ℚ) • g))) * ((c * (M : ℚ))⁻¹ • invB11 g) := by
                    simp only [mul_assoc]
              _ = (c * (M : ℚ))⁻¹ • invB11 g := by rw [invB11_mul hg', one_mul]
          rw [hinv, smul_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
            smul_smul, inv_mul_cancel₀ hcm, one_smul]
        rw [idealAct11_eq_of_rep hD_neg hD_fund 𝔞 h𝔞_ne hφ₁ hg' hEq_a (by rw [hconj_eq]; exact hφ₂)]
        congr 1; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hconj_eq))
      · -- `k = 2 * q + 1` is odd: `tau11 (clKAct11 [𝔞] x₁) = x₂`
        right
        have hk_eq : j11 ^ (2 * q + 1) = (⟨(-11 : ℚ) ^ q, 0, 0, 0⟩ : B11) * j11 := by
          rw [pow_succ, hj11_pow q]
        set c : ℚ := ((-11 : ℚ) ^ q)⁻¹
        have hc0 : c ≠ 0 := inv_ne_zero (pow_ne_zero q (by norm_num))
        have hc_mul : c * (-11 : ℚ) ^ q = 1 := inv_mul_cancel₀ (pow_ne_zero q (by norm_num))
        have hc_one : c • (⟨(-11 : ℚ) ^ q, 0, 0, 0⟩ : B11) = 1 := by ext <;> simp [hc_mul]
        set g' : B11 := invB11 j11 * (c • gM)
        have hg' : g' ≠ 0 := by
          intro h0
          have h1 := congrArg (j11 * ·) h0
          rw [← mul_assoc, mul_invB11 j11_ne_zero, one_mul, mul_zero] at h1
          exact hgM (by simpa [hc0] using congrArg (c⁻¹ • ·) h1)
        have hEq_a : idealProd11 φ₁ (R11 i₁) 𝔞 = (R11 i₂).map (AddMonoidHom.mulRight g') := by
          ext z; constructor
          · intro hz
            have hmem : j11 ^ (2 * q + 1) * z ∈ L := by
              change j11 ^ (2 * q + 1) * z ∈ (R11 i₂).map (AddMonoidHom.mulRight gM)
              rw [hL_fact]; exact ⟨z, hz, rfl⟩
            rcases hmem with ⟨a, ha, haz⟩
            refine ⟨j11Conj a, j11Conj_R11 i₂ ha, ?_⟩
            change j11Conj a * (invB11 j11 * (c • gM)) = z
            rw [j11Conj_eq_conjB11]
            change (j11 * a * invB11 j11) * (invB11 j11 * (c • gM)) = z
            have hja : (j11 * a * invB11 j11) * invB11 j11 = invB11 j11 * a := by
              rw [invB11_j11_eq]; ext <;> simp [j11] <;> ring
            rw [← mul_assoc, hja, mul_assoc, Algebra.mul_smul_comm,
              show a * gM = j11 ^ (2 * q + 1) * z from haz, hk_eq,
              ← Algebra.smul_mul_assoc, ← Algebra.smul_mul_assoc, hc_one, one_mul,
              ← mul_assoc, invB11_mul j11_ne_zero, one_mul]
          · rintro ⟨a, ha, rfl⟩
            have hja : j11Conj a ∈ R11 i₂ := j11Conj_R11 i₂ ha
            have hmem : j11Conj a * gM ∈ (idealProd11 φ₁ (R11 i₁) 𝔞).map (AddMonoidHom.mulLeft (j11 ^ (2 * q + 1))) :=
              hL_fact ▸ ⟨j11Conj a, hja, rfl⟩
            rcases hmem with ⟨w, hw, hwz⟩
            have heq : a * g' = w := by
              have h1 : a * invB11 j11 = invB11 j11 * j11Conj a := by
                rw [j11Conj_eq_conjB11]; change a * invB11 j11 = invB11 j11 * (j11 * a * invB11 j11)
                rw [← mul_assoc, ← mul_assoc, invB11_mul j11_ne_zero, one_mul]
              change a * (invB11 j11 * (c • gM)) = w
              rw [← mul_assoc, h1, mul_assoc, Algebra.mul_smul_comm,
                ← show j11 ^ (2 * q + 1) * w = j11Conj a * gM from hwz, hk_eq,
                ← Algebra.smul_mul_assoc, ← Algebra.smul_mul_assoc, hc_one, one_mul,
                ← mul_assoc, invB11_mul j11_ne_zero, one_mul]
            change a * g' ∈ idealProd11 φ₁ (R11 i₁) 𝔞
            rwa [heq]
        have hconj_eq : j11Conj.toAlgHom.comp ((conjB11 hg').toAlgHom.comp φ₁) = φ₂ := by
          apply AlgHom.ext; intro z
          change j11Conj (conjB11 hg' (φ₁ z)) = φ₂ z
          rw [hφ₂_eq z, j11Conj_eq_conjB11]
          change j11 * ((invB11 j11 * (c • ((M : ℚ) • g))) * φ₁ z *
              invB11 (invB11 j11 * (c • ((M : ℚ) • g)))) * invB11 j11 = g * φ₁ z * invB11 g
          have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
          have hcm : c * (M : ℚ) ≠ 0 := mul_ne_zero hc0 hMq
          have hinv : invB11 (invB11 j11 * (c • ((M : ℚ) • g))) =
              ((c * (M : ℚ))⁻¹ • invB11 g) * j11 := by
            calc invB11 (invB11 j11 * (c • ((M : ℚ) • g)))
                = invB11 (invB11 j11 * (c • ((M : ℚ) • g))) *
                    ((invB11 j11 * (c • ((M : ℚ) • g))) * (((c * (M : ℚ))⁻¹ • invB11 g) * j11)) := by
                      rw [smul_smul, mul_assoc (invB11 j11), ← mul_assoc ((c * (M : ℚ)) • g),
                        Algebra.smul_mul_assoc, Algebra.mul_smul_comm ((c * (M : ℚ))⁻¹) g (invB11 g),
                        smul_smul, mul_inv_cancel₀ hcm, one_smul, mul_invB11 hg, one_mul,
                        invB11_mul j11_ne_zero, mul_one]
              _ = (invB11 (invB11 j11 * (c • ((M : ℚ) • g))) * (invB11 j11 * (c • ((M : ℚ) • g)))) *
                    (((c * (M : ℚ))⁻¹ • invB11 g) * j11) := by simp only [mul_assoc]
              _ = ((c * (M : ℚ))⁻¹ • invB11 g) * j11 := by rw [invB11_mul hg', one_mul]
          rw [hinv, smul_smul]
          calc j11 * (invB11 j11 * ((c * (M : ℚ)) • g) * φ₁ z * (((c * (M : ℚ))⁻¹ • invB11 g) * j11)) *
                invB11 j11
              = (j11 * invB11 j11) * ((c * (M : ℚ)) • g) * φ₁ z * ((c * (M : ℚ))⁻¹ • invB11 g) *
                  (j11 * invB11 j11) := by simp only [mul_assoc]
            _ = g * φ₁ z * invB11 g := by
                  rw [mul_invB11 j11_ne_zero, one_mul, mul_one, Algebra.mul_smul_comm,
                    Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, smul_smul,
                    inv_mul_cancel₀ hcm, one_smul]
        have hφ' : (conjB11 hg').toAlgHom.comp φ₁ (omegaD D) ∈ O11 i₂ := by
          have h1 : j11Conj ((conjB11 hg').toAlgHom.comp φ₁ (omegaD D)) = φ₂ (omegaD D) :=
            AlgHom.congr_fun hconj_eq (omegaD D)
          rw [← j11Conj_invol ((conjB11 hg').toAlgHom.comp φ₁ (omegaD D)), h1]
          cases i₂; exact j11Conj_O1 hφ₂; exact j11Conj_O2 hφ₂
        rw [idealAct11_eq_of_rep hD_neg hD_fund 𝔞 h𝔞_ne hφ₁ hg' hEq_a hφ']
        change Quotient.mk (embSetoid11 D) ⟨i₂, j11Conj.toAlgHom.comp ((conjB11 hg').toAlgHom.comp φ₁), _⟩ = _
        congr 1; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hconj_eq))

private lemma not_isSquare_zmod11_of_chiD_neg_one {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D)
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    ¬ IsSquare (D : ZMod 11) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact (legendreSym.eq_neg_one_iff 11).mp (chiD_eval_eq_legendreSym hD_fund (by decide) hχ11)

private lemma dvd11_of_sq_sub_D_mul_sq {D : ℤ} (hnot_sq : ¬ IsSquare (D : ZMod 11))
    {a b : ℤ} (h : (11 : ℤ) ∣ a ^ 2 - D * b ^ 2) : (11 : ℤ) ∣ a ∧ (11 : ℤ) ∣ b := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hz : (a : ZMod 11) ^ 2 - (D : ZMod 11) * (b : ZMod 11) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr h
    simpa using this
  have hb0 : (b : ZMod 11) = 0 := by
    by_contra hb
    apply hnot_sq
    refine ⟨(a : ZMod 11) * (b : ZMod 11)⁻¹, ?_⟩
    have h1 : (D : ZMod 11) * (b : ZMod 11) ^ 2 = (a : ZMod 11) ^ 2 := sub_eq_zero.mp hz |>.symm
    calc (D : ZMod 11) = ((D : ZMod 11) * (b : ZMod 11) ^ 2) * ((b : ZMod 11) ^ 2)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hb), mul_one]
      _ = (a : ZMod 11) ^ 2 * ((b : ZMod 11) ^ 2)⁻¹ := by rw [h1]
      _ = ((a : ZMod 11) * (b : ZMod 11)⁻¹) * ((a : ZMod 11) * (b : ZMod 11)⁻¹) := by ring
  have ha0 : (a : ZMod 11) = 0 := by
    rw [hb0, zero_pow two_ne_zero, mul_zero, sub_zero] at hz
    exact sq_eq_zero_iff.mp hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 11).mp ha0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 11).mp hb0⟩

private lemma not_sq_sub_D_mul_sq_eq_eleven_mul {D : ℤ} (hnot_sq : ¬ IsSquare (D : ZMod 11))
    (r : ℕ) (hr : ¬ 11 ∣ r) :
    ∀ (d : ℕ), 0 < d → ∀ (a b : ℤ), a ^ 2 - D * b ^ 2 ≠ 11 * (r : ℤ) * (d : ℤ) ^ 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd a b heq
    have hdvd11 : (11 : ℤ) ∣ a ^ 2 - D * b ^ 2 := ⟨(r : ℤ) * (d : ℤ) ^ 2, by linarith⟩
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := dvd11_of_sq_sub_D_mul_sq hnot_sq hdvd11
    have h1 : 11 * (a' ^ 2 - D * b' ^ 2) = (r : ℤ) * (d : ℤ) ^ 2 := by linarith
    have h11_rd : (11 : ℤ) ∣ (r : ℤ) * (d : ℤ) ^ 2 := ⟨a' ^ 2 - D * b' ^ 2, h1.symm⟩
    have h11_d2 : (11 : ℤ) ∣ (d : ℤ) ^ 2 :=
      ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 11)).dvd_mul.mp h11_rd).resolve_left
        (fun h ↦ hr (Int.ofNat_dvd.mp h))
    have h11_d : 11 ∣ d :=
      Int.ofNat_dvd.mp ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 11)).dvd_of_dvd_pow h11_d2)
    obtain ⟨d', rfl⟩ := h11_d
    have hd'_pos : 0 < d' := by omega
    have hd'_lt : d' < 11 * d' := by omega
    refine ih d' hd'_lt hd'_pos a' b' ?_
    push_cast at h1
    linarith

private lemma mem_span_eleven_of_eleven_dvd_norm {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hnot_sq : ¬ IsSquare (D : ZMod 11))
    (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))
    (hdvd : (11 : ℤ) ∣ (4 * (α.1.re ^ 2 - (D : ℚ) * α.1.im ^ 2)).num) :
    α ∈ Ideal.span {((11 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
  obtain ⟨m, n, hmn⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund α.1).mp α.2
  have h4nr : 4 * (α.1.re ^ 2 - (D : ℚ) * α.1.im ^ 2) = (((2 * m + n * D) ^ 2 - D * n ^ 2 : ℤ) : ℚ) := by
    rw [hmn]; simp [omegaD]; ring
  rw [h4nr, Rat.num_intCast] at hdvd
  obtain ⟨h1, h2⟩ := dvd11_of_sq_sub_D_mul_sq hnot_sq hdvd
  obtain ⟨n', hn'⟩ := h2
  have hm_dvd : (11 : ℤ) ∣ 2 * m := by
    have : 2 * m = (2 * m + n * D) - n * D := by ring
    rw [this]; exact dvd_sub h1 (dvd_mul_of_dvd_left ⟨n', hn'⟩ D)
  have h11_m : (11 : ℤ) ∣ m :=
    ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 11)).dvd_mul.mp hm_dvd).resolve_left (by decide)
  obtain ⟨m', hm'⟩ := h11_m
  rw [Ideal.mem_span_singleton]
  let β : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) :=
    ⟨(m' : QuadraticAlgebra ℚ (D : ℚ) 0) + (n' : QuadraticAlgebra ℚ (D : ℚ) 0) * omegaD D,
      (mem_O_K_iff_exists_int hD_neg hD_fund _).mpr ⟨m', n', rfl⟩⟩
  refine ⟨β, ?_⟩
  ext1
  change (α.1 : QuadraticAlgebra ℚ (D : ℚ) 0) =
    ((11 : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) * ((m' : _) + (n' : _) * omegaD D)
  rw [hmn, hm', hn']
  push_cast; ring

private lemma span_eleven_isPrime {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (hnot_sq : ¬ IsSquare (D : ZMod 11)) :
    (Ideal.span {((11 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}).IsPrime := by
  rw [Ideal.isPrime_iff]
  constructor
  · intro htop
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
    obtain ⟨α, hα⟩ := htop
    obtain ⟨m, n, hmn⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund α.1).mp α.2
    have h1 : (1 : QuadraticAlgebra ℚ (D : ℚ) 0) = (11 : ℚ) • ((m : _) + (n : _) * omegaD D) := by
      have h := congrArg Subtype.val hα
      change (1 : QuadraticAlgebra ℚ (D : ℚ) 0) = ((11 : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) * α.1 at h
      rw [h, hmn]; ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; ring
    have him := congrArg QuadraticAlgebra.im h1
    have hre := congrArg QuadraticAlgebra.re h1
    simp [omegaD, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at him hre
    rw [him] at hre
    simp only [Int.cast_zero, zero_mul, mul_zero, add_zero] at hre
    have hm : (11 : ℤ) * m = 1 := by exact_mod_cast (by push_cast; linarith : ((11 * m : ℤ) : ℚ) = 1)
    omega
  · intro x y hxy
    rw [Ideal.mem_span_singleton] at hxy
    obtain ⟨z, hz⟩ := hxy
    have hnr_int : ∀ u : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0),
        ∃ k : ℤ, (4 * (u.1.re ^ 2 - (D : ℚ) * u.1.im ^ 2)) = (k : ℚ) := by
      intro u
      obtain ⟨m, n, hmn⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund u.1).mp u.2
      refine ⟨(2 * m + n * D) ^ 2 - D * n ^ 2, ?_⟩
      rw [hmn]; simp [omegaD]; ring
    obtain ⟨kx, hkx⟩ := hnr_int x
    obtain ⟨ky, hky⟩ := hnr_int y
    obtain ⟨kz, hkz⟩ := hnr_int z
    have hmul : ((kx * ky : ℤ) : ℚ) = ((4 * 121 * kz : ℤ) : ℚ) := by
      have h1 : (x.1 * y.1).re ^ 2 - (D : ℚ) * (x.1 * y.1).im ^ 2 =
          (x.1.re ^ 2 - (D : ℚ) * x.1.im ^ 2) * (y.1.re ^ 2 - (D : ℚ) * y.1.im ^ 2) := by
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring
      have h2 : (x.1 * y.1) = (11 : ℚ) • z.1 := by
        have h := congrArg Subtype.val hz
        change x.1 * y.1 = ((11 : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) * z.1 at h
        rw [h]; ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
      have h3 : (x.1 * y.1).re ^ 2 - (D : ℚ) * (x.1 * y.1).im ^ 2 =
          121 * (z.1.re ^ 2 - (D : ℚ) * z.1.im ^ 2) := by
        rw [h2]; simp; ring
      push_cast
      linarith [show (kx : ℚ) * (ky : ℚ) = 16 * ((x.1.re ^ 2 - (D : ℚ) * x.1.im ^ 2) *
          (y.1.re ^ 2 - (D : ℚ) * y.1.im ^ 2)) by rw [← hkx, ← hky]; ring]
    have hmul_z : kx * ky = 4 * 121 * kz := by exact_mod_cast hmul
    have h11_dvd : (11 : ℤ) ∣ kx * ky := ⟨4 * 11 * kz, by linarith⟩
    rcases (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 11)).dvd_mul.mp h11_dvd with hx | hy
    · left; exact mem_span_eleven_of_eleven_dvd_norm hD_neg hD_fund hnot_sq x (by rw [hkx, Rat.num_intCast]; exact hx)
    · right; exact mem_span_eleven_of_eleven_dvd_norm hD_neg hD_fund hnot_sq y (by rw [hky, Rat.num_intCast]; exact hy)

private lemma exists_classGroup_rep_not_le_eleven {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    ∃ 𝔞 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))),
      ClassGroup.mk0 𝔞 = A ∧ ¬ (𝔞.1 ≤ Ideal.span {((11 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) := by
  obtain ⟨𝔞, rfl⟩ := ClassGroup.mk0_surjective A
  suffices h : ∀ n : ℕ, ∀ 𝔞 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))),
      Ideal.absNorm 𝔞.1 = n →
      ∃ 𝔟 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))),
        ClassGroup.mk0 𝔟 = ClassGroup.mk0 𝔞 ∧
          ¬ (𝔟.1 ≤ Ideal.span {((11 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) by
    exact h (Ideal.absNorm 𝔞.1) 𝔞 rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝔞 hn
    by_cases hle : 𝔞.1 ≤ Ideal.span {((11 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}
    · obtain ⟨𝔟, h𝔟_eq⟩ := Ideal.dvd_iff_le.mpr hle
      have h𝔞_ne : 𝔞.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2
      have h𝔟_ne : 𝔟 ≠ ⊥ := fun hbot ↦ h𝔞_ne (by rw [h𝔟_eq, hbot, Ideal.mul_bot])
      let 𝔟0 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :=
        ⟨𝔟, mem_nonZeroDivisors_iff_ne_zero.mpr h𝔟_ne⟩
      have h11_ne : ((11 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ≠ 0 := by
        intro h0
        have hre := congrArg (fun x : 𝓞 _ ↦ (x : QuadraticAlgebra ℚ (D : ℚ) 0).re) h0
        change (((11 : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0)).re = 0 at hre
        rw [QuadraticAlgebra.re_intCast] at hre
        norm_num at hre
      have hmk_eq : ClassGroup.mk0 𝔟0 = ClassGroup.mk0 𝔞 := by
        rw [ClassGroup.mk0_eq_mk0_iff]
        refine ⟨((11 : ℤ) : 𝓞 _), 1, h11_ne, one_ne_zero, ?_⟩
        simp only [Ideal.span_singleton_one, Ideal.top_mul]
        exact h𝔟_eq.symm
      have hnorm_pos : 0 < Ideal.absNorm 𝔟 := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔟_ne)
      have hnorm11 : 1 < Ideal.absNorm (Ideal.span {((11 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) := by
        by_contra hle1
        have hpos : 0 < Ideal.absNorm (Ideal.span {((11 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp h11_ne))
        have heq1 : Ideal.absNorm (Ideal.span {((11 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) = 1 := by omega
        have htop := Ideal.absNorm_eq_one_iff.mp heq1
        rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
        obtain ⟨α, hα⟩ := htop
        obtain ⟨m, k, hmk⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund α.1).mp α.2
        have h1 : (1 : QuadraticAlgebra ℚ (D : ℚ) 0) = (11 : ℚ) • ((m : _) + (k : _) * omegaD D) := by
          have h := congrArg Subtype.val hα
          change (1 : QuadraticAlgebra ℚ (D : ℚ) 0) = ((11 : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) * α.1 at h
          rw [h, hmk]; ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; ring
        have him := congrArg QuadraticAlgebra.im h1
        have hre := congrArg QuadraticAlgebra.re h1
        simp [omegaD, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at him hre
        rw [him] at hre
        simp only [Int.cast_zero, zero_mul, mul_zero, add_zero] at hre
        have hm : (11 : ℤ) * m = 1 := by exact_mod_cast (by push_cast; linarith : ((11 * m : ℤ) : ℚ) = 1)
        omega
      have hlt : Ideal.absNorm 𝔟0.1 < n := by
        rw [← hn, h𝔟_eq, map_mul]
        exact lt_mul_of_one_lt_left hnorm_pos hnorm11
      obtain ⟨𝔠, h𝔠_mk, h𝔠_not⟩ := ih (Ideal.absNorm 𝔟0.1) hlt 𝔟0 rfl
      exact ⟨𝔠, h𝔠_mk.trans hmk_eq, h𝔠_not⟩
    · exact ⟨𝔞, rfl, hle⟩

private lemma nrd_O11_int (j : Bool) {y : B11} (hy : y ∈ O11 j) :
    ∃ k : ℤ, nrd y = (k : ℚ) := by
  cases j
  · obtain ⟨v, rfl⟩ := hy
    exact ⟨v 0 ^ 2 + v 0 * v 2 + 3 * v 2 ^ 2 + v 1 ^ 2 + v 1 * v 3 + 3 * v 3 ^ 2,
      by simp [nrd, TauTrack.GrossZagier.ofCoord_O1]; ring⟩
  · obtain ⟨v, rfl⟩ := hy
    exact ⟨v 0 ^ 2 - v 0 * v 1 - v 0 * v 2 + v 1 ^ 2 + v 1 * v 2 + v 1 * v 3 +
      4 * v 2 ^ 2 + 4 * v 2 * v 3 + 4 * v 3 ^ 2,
      by simp [nrd, TauTrack.GrossZagier.ofCoord_O2]; ring⟩

private lemma nrd_unit_O11 (j : Bool) (u : (O11 j)ˣ) : nrd (u.1 : B11) = 1 := by
  have hu_ne : (u.1 : B11) ≠ 0 := unit_O11_ne_zero j u
  have h1 : nrd (u.1 : B11) * nrd (u.inv : B11) = 1 := by
    rw [← nrd_mul_B11, show (u.1 : B11) * (u.inv : B11) = 1 from congrArg Subtype.val u.val_inv]
    simp [nrd]
  obtain ⟨k1, hk1⟩ := nrd_O11_int j u.1.2
  obtain ⟨k2, hk2⟩ := nrd_O11_int j u.inv.2
  have hk1_pos : 0 < k1 := by exact_mod_cast hk1 ▸ nrd_pos_B11 hu_ne
  have hk2_pos : 0 < k2 := by exact_mod_cast hk2 ▸ nrd_pos_B11 (unit_O11_ne_zero j u⁻¹)
  have hk12 : k1 * k2 = 1 := by
    exact_mod_cast (by push_cast; rw [← hk1, ← hk2]; exact h1 : ((k1 * k2 : ℤ) : ℚ) = 1)
  have hk1_eq : k1 = 1 := by nlinarith
  rw [hk1, hk1_eq, Int.cast_one]

private lemma nrd_j11Conj (x : B11) : nrd (j11Conj x) = nrd x := by
  rw [j11Conj_eq_conjB11]; change nrd (j11 * x * invB11 j11) = nrd x
  rw [nrd_mul_B11, nrd_mul_B11, nrd_j11, invB11_j11_eq]
  have : nrd ((-1 / 11 : ℚ) • j11) = 1 / 11 := by simp [nrd, j11]; norm_num
  rw [this]; ring

private lemma nrd_algHom_B11 {D : ℤ} (hD_neg : D < 0)
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11) (α : QuadraticAlgebra ℚ (D : ℚ) 0) :
    nrd (φ α) = α.re ^ 2 - (D : ℚ) * α.im ^ 2 := by
  have hδ : φ ⟨0, 1⟩ * φ ⟨0, 1⟩ = ((D : ℚ) : B11) := by
    rw [← map_mul, show (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) * ⟨0, 1⟩ =
        algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) (D : ℚ) by
      ext <;> simp]
    rw [AlgHom.commutes]
    ext <;> simp
  have hre_δ : (φ ⟨0, 1⟩).re = 0 := by
    have hsq := mul_self_eq (φ ⟨0, 1⟩)
    rw [hδ] at hsq
    have himI := congrArg QuaternionAlgebra.imI hsq
    have himJ := congrArg QuaternionAlgebra.imJ hsq
    have himK := congrArg QuaternionAlgebra.imK hsq
    simp at himI himJ himK
    by_contra hne
    have hI : (φ ⟨0, 1⟩).imI = 0 := himI.resolve_left hne
    have hJ : (φ ⟨0, 1⟩).imJ = 0 := himJ.resolve_left hne
    have hK : (φ ⟨0, 1⟩).imK = 0 := himK.resolve_left hne
    have hre2 := congrArg QuaternionAlgebra.re hδ
    simp [hI, hJ, hK] at hre2
    have hD_q : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
    nlinarith [sq_nonneg (φ ⟨0, 1⟩).re]
  have hnrd_δ : nrd (φ ⟨0, 1⟩) = -(D : ℚ) := by
    have hmul := mul_star_eq_nrd (φ ⟨0, 1⟩)
    have hst : star (φ ⟨0, 1⟩) = -(φ ⟨0, 1⟩) := by ext <;> simp [hre_δ]
    rw [hst, mul_neg, hδ] at hmul
    have hre := congrArg QuaternionAlgebra.re hmul
    simp at hre; linarith
  have hα_decomp : φ α = (α.re : ℚ) • (1 : B11) + (α.im : ℚ) • φ ⟨0, 1⟩ := by
    have hdec : α = (α.re : ℚ) • (1 : QuadraticAlgebra ℚ (D : ℚ) 0) + (α.im : ℚ) • ⟨0, 1⟩ := by
      ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    conv_lhs => rw [hdec]
    rw [map_add, map_smul, map_smul, map_one]
  rw [hα_decomp]
  have hnr : nrd ((α.re : ℚ) • (1 : B11) + (α.im : ℚ) • φ ⟨0, 1⟩) =
      α.re ^ 2 + α.im ^ 2 * nrd (φ ⟨0, 1⟩) := by
    simp [nrd, hre_δ]; ring
  rw [hnr, hnrd_δ]; ring

private lemma tau11_ne_clKAct11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1)
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (x : X11 D) :
    tau11 D (clKAct11 hD_neg hD_fund A x) ≠ x := by
  intro hEq
  have hnot_sq : ¬ IsSquare (D : ZMod 11) := not_isSquare_zmod11_of_chiD_neg_one hD_fund hχ11
  have hA2 : A * A = 1 := by
    apply clKAct11_free hD_neg hD_fund (x := x)
    rw [clKAct11_mul]
    have hAx : clKAct11 hD_neg hD_fund A x = tau11 D x := by
      conv_rhs => rw [← hEq]
      rw [tau11_invol]
    calc clKAct11 hD_neg hD_fund A (clKAct11 hD_neg hD_fund A x)
        = clKAct11 hD_neg hD_fund A (tau11 D x) := by rw [hAx]
      _ = tau11 D (clKAct11 hD_neg hD_fund A x) := (clKAct11_tau11 hD_neg hD_fund A x).symm
      _ = x := hEq
  obtain ⟨𝔞, rfl, h𝔞_not11⟩ := exists_classGroup_rep_not_le_eleven hD_neg hD_fund A
  have h𝔞_ne : 𝔞.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2
  have h𝔞2_princ : Submodule.IsPrincipal (𝔞.1 * 𝔞.1) := by
    have h1 : ClassGroup.mk0 (𝔞 * 𝔞) = 1 := by rw [map_mul]; exact hA2
    rwa [ClassGroup.mk0_eq_one_iff] at h1
  obtain ⟨β, hβ_span⟩ := h𝔞2_princ
  have h𝔞2_eq : 𝔞.1 * 𝔞.1 = Ideal.span {β} := by
    simpa only [Ideal.submodule_span_eq] using hβ_span
  have hβ_not11 : β ∉ Ideal.span {((11 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
    intro hmem
    have hle : 𝔞.1 * 𝔞.1 ≤ Ideal.span {((11 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
      rw [h𝔞2_eq]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
    have hp := span_eleven_isPrime hD_neg hD_fund hnot_sq
    rcases hp.mul_le.mp hle with h | h <;> exact h𝔞_not11 h
  induction x using Quotient.ind with
  | _ x =>
    rcases x with ⟨i, φ, hφ⟩
    rw [clKAct11_mk0] at hEq
    obtain ⟨j, g, hg, hL_eq, hφ'⟩ := idealProd11_rep hD_neg hD_fund i φ hφ 𝔞.1 h𝔞_ne
    rw [idealAct11_eq_of_rep hD_neg hD_fund 𝔞.1 h𝔞_ne hφ hg hL_eq hφ'] at hEq
    dsimp only [tau11] at hEq
    have hrel := Quotient.exact hEq
    obtain ⟨hij, u, hu⟩ := hrel
    dsimp only at hij u hu
    subst hij
    have hu_ne : (u.1 : B11) ≠ 0 := unit_O11_ne_zero j u
    -- `g ∈ O11 j` (since `idealProd11 φ (R11 j) 𝔞 ≤ R11 j`)
    have hg_O : g ∈ O11 j := by
      rw [← mul_mem_R11_iff j]
      intro a ha
      have hle := idealProd11_le φ
        (fun γ z hz ↦ (mul_mem_R11_iff j _).mpr (algHom_mem_O11 hD_neg hD_fund j φ hφ γ) z hz) 𝔞.1
      exact hle (hL_eq ▸ ⟨a, ha, rfl⟩)
    -- `nrd g` is a positive natural number `r`
    obtain ⟨n_g, hn_g⟩ := nrd_O11_int j hg_O
    have hn_g_pos : 0 < n_g := by exact_mod_cast hn_g ▸ nrd_pos_B11 hg
    set r : ℕ := n_g.toNat
    have hr_eq : nrd g = (r : ℚ) := by
      rw [hn_g]; exact_mod_cast (Int.toNat_of_nonneg hn_g_pos.le).symm
    -- `u.1 * j11 * g` commutes with `φ`, so `u.1 * j11 * g = φ α`
    have hcomm : ∀ z, ((u.1 : B11) * j11 * g) * φ z = φ z * ((u.1 : B11) * j11 * g) := by
      intro z
      have hz := hu z
      simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply, j11Conj_eq_conjB11] at hz
      have hz' : φ z = (u.1 : B11) * (j11 * (g * φ z * invB11 g) * invB11 j11) * invB11 (u.1 : B11) := hz
      symm
      calc φ z * ((u.1 : B11) * j11 * g)
          = (u.1 : B11) * (j11 * (g * φ z * invB11 g) * invB11 j11) * (invB11 (u.1 : B11) * (u.1 : B11)) * j11 * g := by
              conv_lhs => rw [hz']
              simp only [mul_assoc]
        _ = (u.1 : B11) * j11 * (g * φ z * invB11 g) * (invB11 j11 * j11) * g := by
              rw [invB11_mul hu_ne, mul_one]; simp only [mul_assoc]
        _ = (u.1 : B11) * j11 * g * φ z * (invB11 g * g) := by
              rw [invB11_mul j11_ne_zero, mul_one]; simp only [mul_assoc]
        _ = ((u.1 : B11) * j11 * g) * φ z := by rw [invB11_mul hg, mul_one]
    obtain ⟨α, hα_eq⟩ := centralizer_K_in_B11 hD_neg φ (hcomm ⟨0, 1⟩)
    -- `nrd (φ α) = 11 * r`
    have hnrd_α : α.re ^ 2 - (D : ℚ) * α.im ^ 2 = 11 * (r : ℚ) := by
      rw [← nrd_algHom_B11 hD_neg φ α, hα_eq, nrd_mul_B11, nrd_mul_B11,
        nrd_unit_O11 j u, nrd_j11, hr_eq, one_mul]
    -- Compute `nrd (φ β) = r ^ 2` by squaring `idealProd11 φ (R11 j) 𝔞`
    have hL2_1 : idealProd11 φ (R11 j) (𝔞.1 * 𝔞.1) = (R11 j).map (AddMonoidHom.mulRight (φ β.1)) := by
      rw [h𝔞2_eq]
      exact idealProd11_span_singleton φ (R11 j)
        (fun γ z hz ↦ (mul_mem_R11_iff j _).mpr (algHom_mem_O11 hD_neg hD_fund j φ hφ γ) z hz) β
    have hL2_2 : idealProd11 φ (R11 j) (𝔞.1 * 𝔞.1) =
        (R11 j).map (AddMonoidHom.mulRight (j11Conj (g * (u.1 : B11)) * g)) := by
      let φ1 := (conjB11 hg).toAlgHom.comp φ
      have huinv_ne : (u.inv : B11) ≠ 0 := unit_O11_ne_zero j u⁻¹
      have hφ1_eq : φ1 = j11Conj.toAlgHom.comp ((conjB11 huinv_ne).toAlgHom.comp φ) := by
        apply AlgHom.ext; intro z
        have hz := hu z
        change φ z = (u.1 : B11) * j11Conj (φ1 z) * invB11 (u.1 : B11) at hz
        have h1 : j11Conj (φ1 z) = (u.inv : B11) * φ z * (u.1 : B11) := by
          rw [hz, invB11_unit_O11]
          have hinv1 : (u.inv : B11) * (u.1 : B11) = 1 := congrArg Subtype.val u.inv_val
          calc j11Conj (φ1 z) = ((u.inv : B11) * (u.1 : B11)) * j11Conj (φ1 z) * ((u.inv : B11) * (u.1 : B11)) := by
                rw [hinv1, one_mul, mul_one]
            _ = (u.inv : B11) * ((u.1 : B11) * j11Conj (φ1 z) * (u.inv : B11)) * (u.1 : B11) := by
                simp only [mul_assoc]
        have h2 := congrArg j11Conj h1
        rw [j11Conj_invol] at h2
        rw [h2]
        change j11Conj ((u.inv : B11) * φ z * (u.1 : B11)) =
          j11Conj ((u.inv : B11) * φ z * invB11 ((u⁻¹).1 : B11))
        rw [invB11_unit_O11 j u⁻¹]; rfl
      have hR_uinv : (R11 j).map (AddMonoidHom.mulRight (u.inv : B11)) = R11 j := by
        ext z; constructor
        · rintro ⟨a, ha, rfl⟩; exact (mul_mem_R11_iff j _).mpr u.inv.2 a ha
        · intro hz
          refine ⟨z * (u.1 : B11), (mul_mem_R11_iff j _).mpr u.1.2 z hz, ?_⟩
          change z * (u.1 : B11) * (u.inv : B11) = z
          rw [mul_assoc, show (u.1 : B11) * (u.inv : B11) = 1 from congrArg Subtype.val u.val_inv, mul_one]
      have hL_uinv : idealProd11 ((conjB11 huinv_ne).toAlgHom.comp φ) (R11 j) 𝔞.1 =
          (R11 j).map (AddMonoidHom.mulRight (g * (u.1 : B11))) := by
        rw [idealProd11_conjB11, hR_uinv, hL_eq, AddSubgroup.map_map]
        congr 1; ext1 z
        change z * g * invB11 ((u⁻¹).1 : B11) = z * (g * (u.1 : B11))
        rw [invB11_unit_O11 j u⁻¹, mul_assoc]; rfl
      have hL_φ1 : idealProd11 φ1 (R11 j) 𝔞.1 =
          (R11 j).map (AddMonoidHom.mulRight (j11Conj (g * (u.1 : B11)))) := by
        rw [hφ1_eq]
        have h1 : idealProd11 (j11Conj.toAlgHom.comp ((conjB11 huinv_ne).toAlgHom.comp φ)) (R11 j) 𝔞.1 =
            (idealProd11 ((conjB11 huinv_ne).toAlgHom.comp φ) (R11 j) 𝔞.1).map j11Conj.toAddMonoidHom := by
          refine le_antisymm ?_ ?_
          · rw [idealProd11, AddSubgroup.closure_le]
            rintro _ ⟨z, hz, γ, hγ, rfl⟩
            refine ⟨j11Conj z * ((conjB11 huinv_ne).toAlgHom.comp φ) (γ : _),
              AddSubgroup.subset_closure ⟨j11Conj z, j11Conj_R11 j hz, γ, hγ, rfl⟩, ?_⟩
            change j11Conj (j11Conj z * ((conjB11 huinv_ne).toAlgHom.comp φ) (γ : _)) = _
            rw [map_mul, j11Conj_invol]; rfl
          · rintro _ ⟨w, hw, rfl⟩
            induction hw using AddSubgroup.closure_induction with
            | mem _ h =>
              rcases h with ⟨z, hz, γ, hγ, rfl⟩
              refine AddSubgroup.subset_closure ⟨j11Conj z, j11Conj_R11 j hz, γ, hγ, ?_⟩
              exact map_mul j11Conj z _
            | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
            | add a b _ _ ha hb => rw [map_add]; exact AddSubgroup.add_mem _ ha hb
            | neg a _ ha => rw [map_neg]; exact AddSubgroup.neg_mem _ ha
        rw [h1, hL_uinv]
        ext z; constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          exact ⟨j11Conj a, j11Conj_R11 j ha, (map_mul j11Conj a (g * (u.1 : B11))).symm⟩
        · rintro ⟨a, ha, rfl⟩
          refine ⟨j11Conj a * (g * (u.1 : B11)), ⟨j11Conj a, j11Conj_R11 j ha, rfl⟩, ?_⟩
          change j11Conj (j11Conj a * (g * (u.1 : B11))) = a * j11Conj (g * (u.1 : B11))
          rw [map_mul, j11Conj_invol]
      rw [← idealProd11_mul_ideal, hL_eq]
      have hmap : idealProd11 φ ((R11 j).map (AddMonoidHom.mulRight g)) 𝔞.1 =
          (idealProd11 φ1 (R11 j) 𝔞.1).map (AddMonoidHom.mulRight g) := by
        rw [show φ1 = (conjB11 hg).toAlgHom.comp φ from rfl, idealProd11_conjB11, AddSubgroup.map_map]
        ext z; simp only [AddSubgroup.mem_map, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulRight]
        constructor
        · intro hz; exact ⟨z, hz, by rw [mul_assoc, invB11_mul hg, mul_one]⟩
        · rintro ⟨w, hw, rfl⟩; rwa [mul_assoc, invB11_mul hg, mul_one]
      rw [hmap, hL_φ1, AddSubgroup.map_map]
      congr 1; ext1 z; exact mul_assoc z (j11Conj (g * (u.1 : B11))) g
    have hβ_ne : β ≠ 0 := by
      intro h0; rw [h0, Ideal.span_singleton_zero] at h𝔞2_eq
      exact mul_ne_zero h𝔞_ne h𝔞_ne h𝔞2_eq
    have hφβ_ne : φ β.1 ≠ 0 := fun h0 ↦
      hβ_ne (Subtype.ext (RingHom.injective φ.toRingHom (h0.trans (map_zero φ).symm)))
    have hgg_ne : j11Conj (g * (u.1 : B11)) * g ≠ 0 := by
      have hgu : g * (u.1 : B11) ≠ 0 := by
        intro h0
        have := congrArg (· * (u.inv : B11)) h0
        rw [mul_assoc, show (u.1 : B11) * (u.inv : B11) = 1 from congrArg Subtype.val u.val_inv,
          mul_one, zero_mul] at this
        exact hg this
      have hjgu : j11Conj (g * (u.1 : B11)) ≠ 0 := fun h0 ↦ hgu (by rw [← j11Conj_invol (g * (u.1 : B11)), h0, map_zero])
      intro h0
      have := congrArg (· * invB11 g) h0
      rw [mul_assoc, mul_invB11 hg, mul_one, zero_mul] at this
      exact hjgu this
    obtain ⟨_, v, hv⟩ := R11_map_mulRight_eq_iff hφβ_ne hgg_ne (hL2_1.symm.trans hL2_2)
    have hnrd_β : β.1.re ^ 2 - (D : ℚ) * β.1.im ^ 2 = (r : ℚ) ^ 2 := by
      rw [← nrd_algHom_B11 hD_neg φ β.1, hv, nrd_mul_B11, nrd_mul_B11,
        nrd_unit_O11 j v, nrd_j11Conj, nrd_mul_B11, hr_eq, nrd_unit_O11 j u]; ring
    have hr_not11 : ¬ 11 ∣ r := by
      intro hdvd
      apply hβ_not11
      apply mem_span_eleven_of_eleven_dvd_norm hD_neg hD_fund hnot_sq β
      rw [hnrd_β]
      have h4r : (4 * (r : ℚ) ^ 2) = ((4 * (r : ℤ) ^ 2 : ℤ) : ℚ) := by push_cast; ring
      rw [h4r, Rat.num_intCast]
      exact dvd_mul_of_dvd_right (dvd_pow (Int.ofNat_dvd.mpr hdvd) two_ne_zero) 4
    -- Clear denominator `d` of `α` in `α.re ^ 2 - D * α.im ^ 2 = 11 * r`
    let d : ℕ := α.re.den * α.im.den
    have hd_pos : 0 < d := Nat.mul_pos (Nat.pos_of_ne_zero α.re.den_nz) (Nat.pos_of_ne_zero α.im.den_nz)
    let a : ℤ := α.re.num * (α.im.den : ℤ)
    let b : ℤ := α.im.num * (α.re.den : ℤ)
    have ha : (d : ℚ) * α.re = (a : ℚ) := by
      dsimp only [d, a]; push_cast
      calc ((α.re.den : ℚ) * (α.im.den : ℚ)) * α.re
          = (α.re * (α.re.den : ℚ)) * (α.im.den : ℚ) := by ring
        _ = (α.re.num : ℚ) * (α.im.den : ℚ) := by rw [Rat.mul_den_eq_num]
    have hb : (d : ℚ) * α.im = (b : ℚ) := by
      dsimp only [d, b]; push_cast
      calc ((α.re.den : ℚ) * (α.im.den : ℚ)) * α.im
          = (α.im * (α.im.den : ℚ)) * (α.re.den : ℚ) := by ring
        _ = (α.im.num : ℚ) * (α.re.den : ℚ) := by rw [Rat.mul_den_eq_num]
    have heq_int : a ^ 2 - D * b ^ 2 = 11 * (r : ℤ) * (d : ℤ) ^ 2 := by
      have hq : ((a ^ 2 - D * b ^ 2 : ℤ) : ℚ) = ((11 * (r : ℤ) * (d : ℤ) ^ 2 : ℤ) : ℚ) := by
        push_cast; rw [← ha, ← hb]
        linear_combination (d : ℚ) ^ 2 * hnrd_α
      exact_mod_cast hq
    exact not_sq_sub_D_mul_sq_eq_eleven_mul hnot_sq r hr_not11 d hd_pos a b heq_int

/-! ### Section 3c: Orbit decomposition `X11 = X11Pos ⊔ tau11(X11Pos)`, fiber counts, and `m = 0` -/

private noncomputable def baseX11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D)
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) : X11 D :=
  let h := exists_base_emb_11 hD_neg hD_fund hχ11
  Quotient.mk (embSetoid11 D) ⟨h.choose, ⟨h.choose_spec.choose, by
    have hmem := h.choose_spec.choose_spec
    dsimp only [O11]
    split_ifs at hmem ⊢ <;> exact hmem⟩⟩

/-- The positive `Cl(K)`-orbit inside `X11 D` (the orbit of `baseX11`). -/
private def X11Pos {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) : Set (X11 D) :=
  { x | ∃ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
    clKAct11 hD_neg hD_fund A (baseX11 hD_neg hD_fund hχ11) = x }

private noncomputable def clK_equiv_X11Pos {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ≃ X11Pos hD_neg hD_fund hχ11 :=
  Equiv.ofBijective
    (fun A ↦ ⟨clKAct11 hD_neg hD_fund A (baseX11 hD_neg hD_fund hχ11), ⟨A, rfl⟩⟩)
    ⟨fun A₁ A₂ h ↦ by
      have h1 : clKAct11 hD_neg hD_fund A₁ (baseX11 hD_neg hD_fund hχ11) =
          clKAct11 hD_neg hD_fund A₂ (baseX11 hD_neg hD_fund hχ11) := congrArg Subtype.val h
      have h2 : clKAct11 hD_neg hD_fund (A₁ * A₂⁻¹) (baseX11 hD_neg hD_fund hχ11) =
          baseX11 hD_neg hD_fund hχ11 := by
        rw [clKAct11_mul, h1, ← clKAct11_mul, mul_inv_cancel, clKAct11_one]
      have h3 := clKAct11_free hD_neg hD_fund h2
      exact eq_of_mul_inv_eq_one h3,
     fun ⟨x, A, hA⟩ ↦ ⟨A, Subtype.ext hA⟩⟩

private noncomputable def X11_equiv_sum_X11Pos {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    X11Pos hD_neg hD_fund hχ11 ⊕ X11Pos hD_neg hD_fund hχ11 ≃ X11 D :=
  Equiv.ofBijective
    (fun s ↦ match s with
      | Sum.inl x => x.1
      | Sum.inr x => tau11 D x.1)
    ⟨by
      rintro (⟨x, A, rfl⟩ | ⟨x, A, rfl⟩) (⟨y, B, rfl⟩ | ⟨y, B, rfl⟩) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exfalso
        change clKAct11 hD_neg hD_fund A (baseX11 hD_neg hD_fund hχ11) =
          tau11 D (clKAct11 hD_neg hD_fund B (baseX11 hD_neg hD_fund hχ11)) at h
        have h1 : tau11 D (clKAct11 hD_neg hD_fund (B * A⁻¹) (baseX11 hD_neg hD_fund hχ11)) =
            baseX11 hD_neg hD_fund hχ11 := by
          rw [clKAct11_mul, clKAct11_tau11, ← h, ← clKAct11_mul, mul_inv_cancel, clKAct11_one]
        exact tau11_ne_clKAct11 hD_neg hD_fund hχ11 (B * A⁻¹) _ h1
      · exfalso
        change tau11 D (clKAct11 hD_neg hD_fund A (baseX11 hD_neg hD_fund hχ11)) =
          clKAct11 hD_neg hD_fund B (baseX11 hD_neg hD_fund hχ11) at h
        have h1 : tau11 D (clKAct11 hD_neg hD_fund (A * B⁻¹) (baseX11 hD_neg hD_fund hχ11)) =
            baseX11 hD_neg hD_fund hχ11 := by
          rw [clKAct11_mul, clKAct11_tau11, h, ← clKAct11_mul, mul_inv_cancel, clKAct11_one]
        exact tau11_ne_clKAct11 hD_neg hD_fund hχ11 (A * B⁻¹) _ h1
      · exact congrArg Sum.inr (Subtype.ext (by
          have h' := congrArg (tau11 D) h
          rwa [tau11_invol, tau11_invol] at h')),
     by
      intro y
      obtain ⟨A, hA | hA⟩ :=
        clKAct11_or_tau11_transitive hD_neg hD_fund (baseX11 hD_neg hD_fund hχ11) y
      · exact ⟨Sum.inl ⟨y, A, hA⟩, rfl⟩
      · exact ⟨Sum.inr ⟨tau11 D y, A, by rw [← hA, tau11_invol]⟩, tau11_invol D y⟩⟩

private lemma finite_X11Pos {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    Finite (X11Pos hD_neg hD_fund hχ11) :=
  Finite.of_equiv _ (clK_equiv_X11Pos hD_neg hD_fund hχ11)

private lemma finite_X11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    Finite (X11 D) := by
  have := finite_X11Pos hD_neg hD_fund hχ11
  exact Finite.of_equiv _ (X11_equiv_sum_X11Pos hD_neg hD_fund hχ11)

private lemma card_X11Pos_eq_classNumber {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    Nat.card (X11Pos hD_neg hD_fund hχ11) =
      Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :=
  (Nat.card_congr (clK_equiv_X11Pos hD_neg hD_fund hχ11)).symm

private lemma card_X11_ord_eq_two_mul_X11Pos {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) (i : Bool) :
    Nat.card { x : X11 D // x.ord = i } =
      2 * Nat.card { x : X11Pos hD_neg hD_fund hχ11 // x.1.ord = i } := by
  have := finite_X11Pos hD_neg hD_fund hχ11
  let e := X11_equiv_sum_X11Pos hD_neg hD_fund hχ11
  let f : { x : X11Pos hD_neg hD_fund hχ11 // x.1.ord = i } ⊕
      { x : X11Pos hD_neg hD_fund hχ11 // x.1.ord = i } → { x : X11 D // x.ord = i } :=
    fun s ↦ match s with
      | Sum.inl ⟨x, hx⟩ => ⟨x.1, hx⟩
      | Sum.inr ⟨x, hx⟩ => ⟨tau11 D x.1, by rw [tau11_ord]; exact hx⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro (⟨x, hx⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩) h
      · have h1 : e (Sum.inl x) = e (Sum.inl y) := congrArg (fun z : { z : X11 D // z.ord = i } ↦ z.1) h
        have h2 := e.injective h1
        exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h2))
      · exfalso
        have h1 : e (Sum.inl x) = e (Sum.inr y) := congrArg (fun z : { z : X11 D // z.ord = i } ↦ z.1) h
        exact Sum.inl_ne_inr (e.injective h1)
      · exfalso
        have h1 : e (Sum.inr x) = e (Sum.inl y) := congrArg (fun z : { z : X11 D // z.ord = i } ↦ z.1) h
        exact Sum.inr_ne_inl (e.injective h1)
      · have h1 : e (Sum.inr x) = e (Sum.inr y) := congrArg (fun z : { z : X11 D // z.ord = i } ↦ z.1) h
        have h2 := e.injective h1
        exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h2))
    · rintro ⟨y, hy⟩
      obtain ⟨s, hx⟩ := e.surjective y
      rcases s with x | x
      · have hx' : x.1 = y := hx
        exact ⟨Sum.inl ⟨x, by rw [hx']; exact hy⟩, Subtype.ext hx'⟩
      · have hx' : tau11 D x.1 = y := hx
        exact ⟨Sum.inr ⟨x, by rw [← tau11_ord D x.1, hx']; exact hy⟩, Subtype.ext hx'⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_sum, two_mul]

/-- The stabilizer in `(O11 i)ˣ` of an optimal embedding `φ ∈ Emb11 D i` is isomorphic to `(𝓞 K)ˣ`. -/
private lemma card_stab_emb11 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))] (i : Bool) (φ : Emb11 D i) :
    Nat.card { u : (O11 i)ˣ // ∀ z, φ.1 z = (u.1 : B11) * φ.1 z * invB11 (u.1 : B11) } =
      Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let f : (𝓞 K)ˣ → { u : (O11 i)ˣ // ∀ z, φ.1 z = (u.1 : B11) * φ.1 z * invB11 (u.1 : B11) } :=
    fun ε ↦
      ⟨⟨⟨φ.1 (ε.1 : K), algHom_mem_O11 hD_neg hD_fund i φ.1 φ.2 ε.1⟩,
        ⟨φ.1 (ε.inv : K), algHom_mem_O11 hD_neg hD_fund i φ.1 φ.2 ε.inv⟩,
        Subtype.ext (by
          change φ.1 (ε.1 : K) * φ.1 (ε.inv : K) = 1
          rw [← map_mul, show (ε.1 : K) * (ε.inv : K) = 1 from congrArg (fun x : 𝓞 K ↦ (x : K)) ε.val_inv, map_one]),
        Subtype.ext (by
          change φ.1 (ε.inv : K) * φ.1 (ε.1 : K) = 1
          rw [← map_mul, show (ε.inv : K) * (ε.1 : K) = 1 from congrArg (fun x : 𝓞 K ↦ (x : K)) ε.inv_val, map_one])⟩,
       fun z ↦ by
        have hmul_K : (ε.1 : K) * (ε.inv : K) = 1 := congrArg (fun x : 𝓞 K ↦ (x : K)) ε.val_inv
        have hε_ne : φ.1 (ε.1 : K) ≠ 0 := by
          intro h0
          have h1 : (ε.1 : K) = 0 := RingHom.injective φ.1.toRingHom (h0.trans (map_zero φ.1).symm)
          rw [h1, zero_mul] at hmul_K
          exact zero_ne_one hmul_K
        have hinv : invB11 (φ.1 (ε.1 : K)) = φ.1 (ε.inv : K) := by
          have hmul : φ.1 (ε.1 : K) * φ.1 (ε.inv : K) = 1 := by
            rw [← map_mul, hmul_K, map_one]
          have := congrArg (invB11 (φ.1 (ε.1 : K)) * ·) hmul
          rw [← mul_assoc, invB11_mul hε_ne, one_mul, mul_one] at this
          exact this.symm
        change φ.1 z = φ.1 (ε.1 : K) * φ.1 z * invB11 (φ.1 (ε.1 : K))
        rw [hinv, ← map_mul, ← map_mul, mul_comm (ε.1 : K) z, mul_assoc, hmul_K, mul_one]⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro ε₁ ε₂ h
      have h1 : φ.1 (ε₁.1 : K) = φ.1 (ε₂.1 : K) := congrArg (fun x ↦ x.1.1.1) h
      exact Units.ext (Subtype.ext (RingHom.injective φ.1.toRingHom h1))
    · rintro ⟨u, hu⟩
      have hu_ne : (u.1 : B11) ≠ 0 := unit_O11_ne_zero i u
      have hcomm : (u.1 : B11) * φ.1 ⟨0, 1⟩ = φ.1 ⟨0, 1⟩ * (u.1 : B11) := by
        have h1 := hu ⟨0, 1⟩
        have h2 := congrArg (· * (u.1 : B11)) h1
        rw [mul_assoc, invB11_mul hu_ne, mul_one] at h2
        exact h2.symm
      obtain ⟨α, hα⟩ := centralizer_K_in_B11 hD_neg φ.1 hcomm
      have hcomm_inv : (u.inv : B11) * φ.1 ⟨0, 1⟩ = φ.1 ⟨0, 1⟩ * (u.inv : B11) := by
        have h1 := congrArg (fun x ↦ (u.inv : B11) * x * (u.inv : B11)) hcomm
        have hmul1 : (u.inv : B11) * (u.1 : B11) = 1 := congrArg Subtype.val u.inv_val
        have hmul2 : (u.1 : B11) * (u.inv : B11) = 1 := congrArg Subtype.val u.val_inv
        simp only [← mul_assoc] at h1
        rw [hmul1, one_mul] at h1
        simp only [mul_assoc] at h1
        rw [hmul2, mul_one] at h1
        exact h1.symm
      obtain ⟨β, hβ⟩ := centralizer_K_in_B11 hD_neg φ.1 hcomm_inv
      have hα_int : IsIntegral ℤ α := by
        have hint : IsIntegral ℤ (φ.1 α) := hα ▸ isIntegral_O11 i u.1.2
        obtain ⟨p, hp_monic, hp_eval⟩ := hint
        refine ⟨p, hp_monic, ?_⟩
        apply RingHom.injective φ.1.toRingHom
        rw [map_zero, ← hp_eval]
        have hφ_z : φ.1.toRingHom.comp (algebraMap ℤ K) = algebraMap ℤ B11 :=
          RingHom.ext fun n ↦ by simp
        rw [← hφ_z]
        exact Polynomial.hom_eval₂ p (algebraMap ℤ K) φ.1.toRingHom α
      have hβ_int : IsIntegral ℤ β := by
        have hint : IsIntegral ℤ (φ.1 β) := hβ ▸ isIntegral_O11 i u.inv.2
        obtain ⟨p, hp_monic, hp_eval⟩ := hint
        refine ⟨p, hp_monic, ?_⟩
        apply RingHom.injective φ.1.toRingHom
        rw [map_zero, ← hp_eval]
        have hφ_z : φ.1.toRingHom.comp (algebraMap ℤ K) = algebraMap ℤ B11 :=
          RingHom.ext fun n ↦ by simp
        rw [← hφ_z]
        exact Polynomial.hom_eval₂ p (algebraMap ℤ K) φ.1.toRingHom β
      let ε : (𝓞 K)ˣ :=
        ⟨⟨α, hα_int⟩, ⟨β, hβ_int⟩,
         Subtype.ext (RingHom.injective φ.1.toRingHom (by
           change φ.1 (α * β) = φ.1 1
           rw [map_mul, map_one, hα, hβ]; exact congrArg Subtype.val u.val_inv)),
         Subtype.ext (RingHom.injective φ.1.toRingHom (by
           change φ.1 (β * α) = φ.1 1
           rw [map_mul, map_one, hα, hβ]; exact congrArg Subtype.val u.inv_val))⟩
      refine ⟨ε, Subtype.ext (Units.ext (Subtype.ext hα))⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf_bij)).symm

/-- Fiber count: `|Emb11 D i| * w_K = |O11 iˣ| * #{x : X11 D | x.ord = i}`. -/
private lemma card_Emb11_mul_units_eq {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) (i : Bool) :
    Nat.card (Emb11 D i) * Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ =
      Nat.card (O11 i)ˣ * Nat.card { x : X11 D // x.ord = i } := by
  have : Finite (O11 i)ˣ := by
    cases i
    · exact Nat.finite_of_card_ne_zero (by change Nat.card O1ˣ ≠ 0; rw [card_units_O1]; omega)
    · exact Nat.finite_of_card_ne_zero (by change Nat.card O2ˣ ≠ 0; rw [card_units_O2]; omega)
  have : Finite { x : X11 D // x.ord = i } := by
    have := finite_X11 hD_neg hD_fund hχ11; infer_instance
  have hrep : ∀ x : { x : X11 D // x.ord = i }, ∃ φ : Emb11 D i, (⟦⟨i, φ⟩⟧ : X11 D) = x.1 := by
    rintro ⟨x, hx⟩
    induction x using Quotient.ind with
    | _ p =>
      rcases p with ⟨j, φ⟩
      change j = i at hx
      subst hx
      exact ⟨φ, rfl⟩
  let rep : { x : X11 D // x.ord = i } → Emb11 D i := fun x ↦ (hrep x).choose
  have hrep_spec : ∀ x, (⟦⟨i, rep x⟩⟧ : X11 D) = x.1 := fun x ↦ (hrep x).choose_spec
  let act : (O11 i)ˣ → Emb11 D i → Emb11 D i := fun u φ ↦
    ⟨(conjB11 (unit_O11_ne_zero i u)).toAlgHom.comp φ.1, by
      change (u.1 : B11) * φ.1 (omegaD D) * invB11 (u.1 : B11) ∈ O11 i
      rw [invB11_unit_O11]
      exact (O11 i).mul_mem ((O11 i).mul_mem u.1.2 φ.2) u.inv.2⟩
  let F : (O11 i)ˣ × { x : X11 D // x.ord = i } → Emb11 D i := fun p ↦ act p.1 (rep p.2)
  have hF_surj : Function.Surjective F := by
    intro φ
    let x : { x : X11 D // x.ord = i } := ⟨⟦⟨i, φ⟩⟧, rfl⟩
    have hrel : embRel11 D ⟨i, rep x⟩ ⟨i, φ⟩ := Quotient.exact (hrep_spec x)
    obtain ⟨_, u, hu⟩ := hrel
    refine ⟨(u, x), Subtype.ext (AlgHom.ext fun z ↦ (hu z).symm)⟩
  have : Finite (Emb11 D i) := Finite.of_surjective F hF_surj
  have hact_quot : ∀ (u : (O11 i)ˣ) (ψ : Emb11 D i),
      (⟦⟨i, act u ψ⟩⟧ : X11 D) = ⟦⟨i, ψ⟩⟧ := fun u ψ ↦
    Quotient.sound ⟨rfl, u⁻¹, fun z ↦ by
      change ψ.1 z = ((u⁻¹).1 : B11) * ((u.1 : B11) * ψ.1 z * invB11 (u.1 : B11)) *
        invB11 ((u⁻¹).1 : B11)
      rw [invB11_unit_O11, invB11_unit_O11 i u⁻¹]
      have hinv1 : ((u⁻¹).1 : B11) * (u.1 : B11) = 1 := congrArg Subtype.val u.inv_val
      have hinv2 : (u.inv : B11) * (u.1 : B11) = 1 := congrArg Subtype.val u.inv_val
      calc ψ.1 z = 1 * ψ.1 z * 1 := by rw [one_mul, mul_one]
        _ = (((u⁻¹).1 : B11) * (u.1 : B11)) * ψ.1 z * ((u.inv : B11) * (u.1 : B11)) := by
            rw [hinv1, hinv2]
        _ = _ := by simp only [mul_assoc]; rfl⟩
  have hfiber : ∀ φ : Emb11 D i,
      Nat.card { p : (O11 i)ˣ × { x : X11 D // x.ord = i } // F p = φ } =
        Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ := by
    intro φ
    obtain ⟨⟨u₀, x₀⟩, hF0⟩ := hF_surj φ
    have hx_uniq : ∀ (u : (O11 i)ˣ) (x : { x : X11 D // x.ord = i }), F (u, x) = φ → x = x₀ := by
      intro u x hux
      apply Subtype.ext
      rw [← hrep_spec x, ← hrep_spec x₀, ← hact_quot u (rep x), ← hact_quot u₀ (rep x₀)]
      exact congrArg (fun ψ : Emb11 D i ↦ (⟦⟨i, ψ⟩⟧ : X11 D)) (hux.trans hF0.symm)
    let g : { u : (O11 i)ˣ // ∀ z, φ.1 z = (u.1 : B11) * φ.1 z * invB11 (u.1 : B11) } ≃
        { p : (O11 i)ˣ × { x : X11 D // x.ord = i } // F p = φ } :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨(v * u₀, x₀), Subtype.ext (AlgHom.ext fun z ↦ by
          have h0 : (u₀.1 : B11) * (rep x₀).1 z * invB11 (u₀.1 : B11) = φ.1 z :=
            congrArg (fun ψ : Emb11 D i ↦ ψ.1 z) hF0
          change ((v * u₀).1 : B11) * (rep x₀).1 z * invB11 ((v * u₀).1 : B11) = φ.1 z
          rw [invB11_unit_O11] at h0
          rw [invB11_unit_O11]
          have hvu : ((v * u₀).1 : B11) = (v.1 : B11) * (u₀.1 : B11) := rfl
          have hvu_inv : ((v * u₀).inv : B11) = (u₀.inv : B11) * (v.inv : B11) := rfl
          rw [hvu, hvu_inv]
          have hvz := hv z
          rw [invB11_unit_O11] at hvz
          calc ((v.1 : B11) * (u₀.1 : B11)) * (rep x₀).1 z * ((u₀.inv : B11) * (v.inv : B11))
              = (v.1 : B11) * ((u₀.1 : B11) * (rep x₀).1 z * (u₀.inv : B11)) * (v.inv : B11) := by
                simp only [mul_assoc]
            _ = (v.1 : B11) * φ.1 z * (v.inv : B11) := by rw [h0]
            _ = φ.1 z := hvz.symm)⟩
        invFun := fun ⟨⟨u, x⟩, hux⟩ ↦
          have hx_eq : x = x₀ := hx_uniq u x hux
          ⟨u * u₀⁻¹, fun z ↦ by
            have h1 : (u.1 : B11) * (rep x₀).1 z * (u.inv : B11) = φ.1 z := by
              have := congrArg (fun ψ : Emb11 D i ↦ ψ.1 z) (hx_eq ▸ hux)
              change (u.1 : B11) * (rep x₀).1 z * invB11 (u.1 : B11) = φ.1 z at this
              rwa [invB11_unit_O11] at this
            have h0 : (u₀.1 : B11) * (rep x₀).1 z * (u₀.inv : B11) = φ.1 z := by
              have := congrArg (fun ψ : Emb11 D i ↦ ψ.1 z) hF0
              change (u₀.1 : B11) * (rep x₀).1 z * invB11 (u₀.1 : B11) = φ.1 z at this
              rwa [invB11_unit_O11] at this
            rw [invB11_unit_O11]
            have hrep_eq : (rep x₀).1 z = (u₀.inv : B11) * φ.1 z * (u₀.1 : B11) := by
              have hinv1 : (u₀.inv : B11) * (u₀.1 : B11) = 1 := congrArg Subtype.val u₀.inv_val
              rw [← h0]; simp only [← mul_assoc, hinv1, one_mul]; simp only [mul_assoc, hinv1, mul_one]
            change φ.1 z = ((u * u₀⁻¹).1 : B11) * φ.1 z * ((u * u₀⁻¹).inv : B11)
            have hmul1 : ((u * u₀⁻¹).1 : B11) = (u.1 : B11) * (u₀.inv : B11) := rfl
            have hmul2 : ((u * u₀⁻¹).inv : B11) = (u₀.1 : B11) * (u.inv : B11) := rfl
            rw [hmul1, hmul2]
            conv_lhs => rw [← h1, hrep_eq]
            simp only [mul_assoc]⟩
        left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (by simp)
        right_inv := fun ⟨⟨u, x⟩, hux⟩ ↦ Subtype.ext (by simp [hx_uniq u x hux]) }
    rw [← Nat.card_congr g, card_stab_emb11 hD_neg hD_fund i φ]
  classical
  let _ := Fintype.ofFinite (O11 i)ˣ
  let _ := Fintype.ofFinite { x : X11 D // x.ord = i }
  let _ := Fintype.ofFinite (Emb11 D i)
  have hsum := Finset.card_eq_sum_card_fiberwise (f := F) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  simp only [Finset.card_univ, Fintype.card_prod] at hsum
  have hfib_eq : ∀ φ : Emb11 D i,
      (Finset.univ.filter fun p ↦ F p = φ).card =
        Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ := by
    intro φ
    rw [← hfiber φ, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [hfib_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [Nat.card_eq_fintype_card (α := Emb11 D i),
    Nat.card_eq_fintype_card (α := (O11 i)ˣ),
    Nat.card_eq_fintype_card (α := { x : X11 D // x.ord = i })]
  linarith

private lemma emb1_mul_units_eq {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    TauTrack.GrossZagier.emb1 D * Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ =
      4 * Nat.card { x : X11 D // x.ord = false } := by
  have h1 := card_Emb11_mul_units_eq hD_neg hD_fund hχ11 false
  rw [show Nat.card (O11 false)ˣ = 4 from card_units_O1] at h1
  have h2 : TauTrack.GrossZagier.emb1 D = Nat.card (Emb11 D false) := by
    rw [TauTrack.GrossZagier.emb1, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (embSetO1Equiv hD_neg)
  rwa [← h2] at h1

private lemma emb2_mul_units_eq {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    TauTrack.GrossZagier.emb2 D * Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ =
      6 * Nat.card { x : X11 D // x.ord = true } := by
  have h1 := card_Emb11_mul_units_eq hD_neg hD_fund hχ11 true
  rw [show Nat.card (O11 true)ˣ = 6 from card_units_O2] at h1
  have h2 : TauTrack.GrossZagier.emb2 D = Nat.card (Emb11 D true) := by
    rw [TauTrack.GrossZagier.emb2, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (embSetO2Equiv hD_neg)
  rwa [← h2] at h1

private lemma emb1_div4_add_emb2_div6 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    (TauTrack.GrossZagier.emb1 D : ℚ) / 4 + (TauTrack.GrossZagier.emb2 D : ℚ) / 6 =
      2 * (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : ℚ) /
        (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℚ) := by
  have := finite_X11 hD_neg hD_fund hχ11
  have := finite_X11Pos hD_neg hD_fund hχ11
  have hsum_X : Nat.card { x : X11 D // x.ord = false } +
      Nat.card { x : X11 D // x.ord = true } =
      2 * Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) := by
    let f : { x : X11 D // x.ord = false } ⊕ { x : X11 D // x.ord = true } → X11 D :=
      fun s ↦ match s with | Sum.inl x => x.1 | Sum.inr x => x.1
    have hf : Function.Bijective f := by
      constructor
      · rintro (⟨x, hx⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩) h
        · exact congrArg Sum.inl (Subtype.ext h)
        · exfalso; change x = y at h; subst h; rw [hx] at hy; exact Bool.false_ne_true hy
        · exfalso; change x = y at h; subst h; rw [hx] at hy; exact Bool.false_ne_true hy.symm
        · exact congrArg Sum.inr (Subtype.ext h)
      · intro x
        cases h : x.ord
        · exact ⟨Sum.inl ⟨x, h⟩, rfl⟩
        · exact ⟨Sum.inr ⟨x, h⟩, rfl⟩
    rw [← Nat.card_sum, Nat.card_congr (Equiv.ofBijective f hf),
      ← Nat.card_congr (X11_equiv_sum_X11Pos hD_neg hD_fund hχ11),
      Nat.card_sum, ← two_mul, card_X11Pos_eq_classNumber hD_neg hD_fund hχ11]
  have hw_pos : 0 < Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ := by
    have := GrossGenus.card_units_O_D hD_neg hD_fund
    split_ifs at this <;> omega
  have hw_ne : (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℚ) ≠ 0 := by
    exact_mod_cast hw_pos.ne'
  have he1 : (TauTrack.GrossZagier.emb1 D : ℚ) *
      (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℚ) =
      4 * (Nat.card { x : X11 D // x.ord = false } : ℚ) := by
    exact_mod_cast emb1_mul_units_eq hD_neg hD_fund hχ11
  have he2 : (TauTrack.GrossZagier.emb2 D : ℚ) *
      (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℚ) =
      6 * (Nat.card { x : X11 D // x.ord = true } : ℚ) := by
    exact_mod_cast emb2_mul_units_eq hD_neg hD_fund hχ11
  have hsum_q : (Nat.card { x : X11 D // x.ord = false } : ℚ) +
      (Nat.card { x : X11 D // x.ord = true } : ℚ) =
      2 * (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : ℚ) := by
    exact_mod_cast hsum_X
  field_simp [hw_ne]
  nlinarith

private lemma coeff11_zero_grossTheta11_eq_grossTraceRHS {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    TauTrack.GrossZagier.coeff11 0
        (TauTrack.GrossZagier.grossTheta11
          ((TauTrack.GrossZagier.emb1 D : ℚ) / 4)
          ((TauTrack.GrossZagier.emb2 D : ℚ) / 6)) =
      GrossTraceLocal.grossTraceRHS 11 hD_fund 0 := by
  simp only [GrossTraceLocal.grossTraceRHS, ↓reduceIte]
  rw [TauTrack.GrossZagier.grossTheta11, map_add, map_add, map_smul, map_smul, map_smul,
    TauTrack.GrossZagier.coeff11_thetaForm, TauTrack.GrossZagier.coeff11_thetaForm,
    TauTrack.GrossZagier.coeff11_thetaForm]
  have h01 : TauTrack.GrossZagier.gram1.lattice.representationNumber (2 * (0 : ℕ)) = 1 := by
    rw [TauTrack.GrossZagier.shells_gram1 0 (by norm_num)]; rfl
  have h012 : TauTrack.GrossZagier.gram12.lattice.representationNumber (2 * (0 : ℕ)) = 1 := by
    rw [TauTrack.GrossZagier.shells_gram12 0 (by norm_num)]; rfl
  have h02 : TauTrack.GrossZagier.gram2.lattice.representationNumber (2 * (0 : ℕ)) = 1 := by
    rw [TauTrack.GrossZagier.shells_gram2 0 (by norm_num)]; rfl
  rw [h01, h012, h02]
  have htheta : GrossTraceLocal.thetaKConstTerm hD_fund =
      (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : ℂ) /
        (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ) := by
    rw [GrossTraceLocal.thetaKConstTerm]
    have hcl := GrossGenus.classNumber_div_card_units_eq_rK_zero hD_neg hD_fund
    have hcard : (Fintype.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : ℂ) =
        (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : ℂ) := by
      rw [Nat.card_eq_fintype_card]
    rw [← hcard]
    exact hcl.symm
  rw [htheta]
  have hsum := congrArg (fun q : ℚ ↦ (q : ℂ)) (emb1_div4_add_emb2_div6 hD_neg hD_fund hχ11)
  push_cast at hsum
  simp only [Nat.cast_one, smul_eq_mul, mul_one]
  push_cast
  linear_combination (1 / 2 : ℂ) * ((TauTrack.GrossZagier.emb1 D : ℂ) / 4 +
    (TauTrack.GrossZagier.emb2 D : ℂ) / 6 +
    2 * (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : ℂ) /
      (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ)) * hsum

/-! ## Section 4: Bimodules, `coeff11_eq_sum_X11Pos`, and Orthogonal Splitting -/

/-- The connecting `(O11 i, O11 j)`-bimodule inside `B11`. -/
private def bimod11 : Bool → Bool → AddSubgroup B11
  | false, false => O1.toAddSubgroup
  | false, true  => I12_11
  | true,  false => I12_11.map (starAddEquiv : B11 ≃+ B11).toAddMonoidHom
  | true,  true  => O2.toAddSubgroup

/-- The norm scale of `bimod11 i j`: `1` if `i = j`, `2` if `i ≠ j`. -/
private def nrdScale11 (i j : Bool) : ℚ := if i = j then 1 else 2

private lemma repNum_eq_ncard_of_basis11 (G : Matrix (Fin 4) (Fin 4) ℤ) (hG : G.IsSymm)
    (bas : Fin 4 → B11) (S : Set B11) (c : ℚ) (hc : c ≠ 0)
    (hrange : Set.range (ofCoord bas) = S) (hinj : Function.Injective (ofCoord bas))
    (hnorm : ∀ x : Fin 4 → ℤ,
      ((2 / c) * nrd (ofCoord bas x) : ℚ) = ((dotProduct (Matrix.vecMul x G) x : ℤ) : ℚ))
    (m : ℕ) :
    (TauCeti.IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hG).representationNumber
      (2 * m) = {b ∈ S | nrd b = c * (m : ℚ)}.ncard := by
  let L := TauCeti.IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hG
  rw [TauCeti.IntegralLattice.representationNumber_def]
  let e := TauCeti.IntegralLattice.ofGramMatrixBasisFunEquiv G hG
  refine Set.ncard_congr (fun v _ ↦ ofCoord bas (e.symm v)) ?_ ?_ ?_
  · intro v hv
    let x := e.symm v
    have hx_eq : (v : Fin 4 → ℚ) = fun j ↦ (x j : ℚ) := by
      have hve := congrArg (fun z : L ↦ (z : Fin 4 → ℚ)) (e.apply_symm_apply v)
      rw [TauCeti.IntegralLattice.coe_ofGramMatrixBasisFunEquiv_apply] at hve
      exact hve.symm
    have hnv : L.norm (v : Fin 4 → ℚ) = 2 * (m : ℚ) := hv
    rw [show L.norm (v : Fin 4 → ℚ) = ((2 / c) * nrd (ofCoord bas x) : ℚ) by
      change (TauCeti.IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hG).norm
        (v : Fin 4 → ℚ) = _
      rw [hx_eq, TauCeti.IntegralLattice.norm_ofGramMatrix_basisFun_intCast, ← hnorm x]] at hnv
    refine ⟨?_, ?_⟩
    · rw [← hrange]; exact ⟨x, rfl⟩
    · have : nrd (ofCoord bas x) = c * (m : ℚ) := by
        have hmul := congrArg (c / 2 * ·) hnv
        field_simp [hc] at hmul
        linarith
      exact this
  · intro v₁ v₂ _ _ h
    have hx := hinj h
    have hx' := congrArg e hx
    simp only [e.apply_symm_apply] at hx'
    exact hx'
  · rintro b ⟨hbS, hnb⟩
    rw [← hrange] at hbS
    obtain ⟨x, rfl⟩ := hbS
    refine ⟨e x, ?_, by simp [e]⟩
    change L.norm (e x : Fin 4 → ℚ) = 2 * (m : ℚ)
    rw [TauCeti.IntegralLattice.coe_ofGramMatrixBasisFunEquiv_apply,
      TauCeti.IntegralLattice.norm_ofGramMatrix_basisFun_intCast, ← hnorm x, hnb]
    field_simp [hc]

private lemma gram1_repNum_eq (m : ℕ) :
    TauTrack.GrossZagier.gram1.lattice.representationNumber (2 * m) =
      {b ∈ (bimod11 false false : Set B11) | nrd b = nrdScale11 false false * (m : ℚ)}.ncard := by
  refine repNum_eq_ncard_of_basis11 TauTrack.GrossZagier.gram1.G TauTrack.GrossZagier.gram1.symm
    TauTrack.GrossZagier.basisO1 (bimod11 false false : Set B11) 1 one_ne_zero ?_ ?_ ?_ m
  · rfl
  · exact fun x y h ↦ coordO1Equiv.injective (Subtype.ext h)
  · intro x
    rw [div_one]
    simp [nrd, TauTrack.GrossZagier.ofCoord_O1, TauTrack.GrossZagier.gram1, dotProduct,
      Matrix.vecMul, Fin.sum_univ_four]
    ring

private lemma gram2_repNum_eq (m : ℕ) :
    TauTrack.GrossZagier.gram2.lattice.representationNumber (2 * m) =
      {b ∈ (bimod11 true true : Set B11) | nrd b = nrdScale11 true true * (m : ℚ)}.ncard := by
  refine repNum_eq_ncard_of_basis11 TauTrack.GrossZagier.gram2.G TauTrack.GrossZagier.gram2.symm
    TauTrack.GrossZagier.basisO2 (bimod11 true true : Set B11) 1 one_ne_zero ?_ ?_ ?_ m
  · rfl
  · exact fun x y h ↦ coordO2Equiv.symm.injective (Subtype.ext h)
  · intro x
    rw [div_one]
    simp [nrd, TauTrack.GrossZagier.ofCoord_O2, TauTrack.GrossZagier.gram2, dotProduct,
      Matrix.vecMul, Fin.sum_univ_four]
    ring

private lemma gram12_repNum_eq (m : ℕ) :
    TauTrack.GrossZagier.gram12.lattice.representationNumber (2 * m) =
      {b ∈ (bimod11 false true : Set B11) | nrd b = nrdScale11 false true * (m : ℚ)}.ncard := by
  refine repNum_eq_ncard_of_basis11 TauTrack.GrossZagier.gram12.G TauTrack.GrossZagier.gram12.symm
    basisI12_11 (bimod11 false true : Set B11) 2 two_ne_zero ?_ ?_ ?_ m
  · rfl
  · exact ofCoord_I12_11_injective
  · intro x
    rw [div_self two_ne_zero, one_mul]
    simp [nrd, ofCoord_I12_11, TauTrack.GrossZagier.gram12, dotProduct, Matrix.vecMul,
      Fin.sum_univ_four]
    ring

private lemma gram12_repNum_eq_symm (m : ℕ) :
    TauTrack.GrossZagier.gram12.lattice.representationNumber (2 * m) =
      {b ∈ (bimod11 true false : Set B11) | nrd b = nrdScale11 true false * (m : ℚ)}.ncard := by
  rw [gram12_repNum_eq m]
  refine Set.ncard_congr (fun b _ ↦ star b) ?_ ?_ ?_
  · rintro b ⟨hb, hnb⟩
    refine ⟨⟨b, hb, rfl⟩, ?_⟩
    have hst : nrd (star b) = nrd b := by simp [nrd]
    rw [hst, hnb]; rfl
  · intro b₁ b₂ _ _ h; exact star_injective h
  · rintro _ ⟨⟨b, hb, rfl⟩, hnb⟩
    have hst : nrd (star b) = nrd b := by simp [nrd]
    change nrd (star b) = nrdScale11 true false * (m : ℚ) at hnb
    rw [hst] at hnb
    exact ⟨b, ⟨hb, by rw [hnb]; rfl⟩, rfl⟩

/-- `coeff11 m (grossTheta11 (e₁/4) (e₂/6))` equals `(2 / w_K²)` times the double sum over
`X11Pos × X11Pos` of representation numbers of `bimod11 x₁.ord x₂.ord`. -/
private lemma coeff11_eq_sum_X11Pos {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) (m : ℕ) :
    letI : Finite (X11Pos hD_neg hD_fund hχ11) := finite_X11Pos hD_neg hD_fund hχ11
    letI : Fintype (X11Pos hD_neg hD_fund hχ11) := Fintype.ofFinite _
    TauTrack.GrossZagier.coeff11 m
        (TauTrack.GrossZagier.grossTheta11
          ((TauTrack.GrossZagier.emb1 D : ℚ) / 4)
          ((TauTrack.GrossZagier.emb2 D : ℚ) / 6)) =
      (2 / (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ) ^ 2) *
        ∑ x₁ : X11Pos hD_neg hD_fund hχ11, ∑ x₂ : X11Pos hD_neg hD_fund hχ11,
          ({b ∈ (bimod11 x₁.1.ord x₂.1.ord : Set B11) |
            nrd b = nrdScale11 x₁.1.ord x₂.1.ord * (m : ℚ)}.ncard : ℂ) := by
  classical
  let : Finite (X11Pos hD_neg hD_fund hχ11) := finite_X11Pos hD_neg hD_fund hχ11
  let : Fintype (X11Pos hD_neg hD_fund hχ11) := Fintype.ofFinite _
  rw [TauTrack.GrossZagier.grossTheta11, map_add, map_add, map_smul, map_smul, map_smul,
    TauTrack.GrossZagier.coeff11_thetaForm, TauTrack.GrossZagier.coeff11_thetaForm,
    TauTrack.GrossZagier.coeff11_thetaForm]
  set r00 : ℂ := ({b ∈ (bimod11 false false : Set B11) | nrd b = nrdScale11 false false * (m : ℚ)}.ncard : ℂ)
  set r01 : ℂ := ({b ∈ (bimod11 false true : Set B11) | nrd b = nrdScale11 false true * (m : ℚ)}.ncard : ℂ)
  set r10 : ℂ := ({b ∈ (bimod11 true false : Set B11) | nrd b = nrdScale11 true false * (m : ℚ)}.ncard : ℂ)
  set r11 : ℂ := ({b ∈ (bimod11 true true : Set B11) | nrd b = nrdScale11 true true * (m : ℚ)}.ncard : ℂ)
  have hr01_10 : r10 = r01 := by
    dsimp only [r10, r01]
    exact_mod_cast (gram12_repNum_eq_symm m).symm.trans (gram12_repNum_eq m)
  rw [gram1_repNum_eq m, gram12_repNum_eq m, gram2_repNum_eq m]
  set wK : ℕ := Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ
  have hwK_pos : 0 < wK := by
    have := GrossGenus.card_units_O_D hD_neg hD_fund
    split_ifs at this <;> omega
  have hwK_ne : (wK : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hwK_pos.ne'
  set c0 : ℕ := (Finset.univ.filter fun x : X11Pos hD_neg hD_fund hχ11 ↦ x.1.ord = false).card
  set c1 : ℕ := (Finset.univ.filter fun x : X11Pos hD_neg hD_fund hχ11 ↦ x.1.ord = true).card
  have hc0 : (TauTrack.GrossZagier.emb1 D : ℂ) / 4 = 2 * (c0 : ℂ) / (wK : ℂ) := by
    have h1 := emb1_mul_units_eq hD_neg hD_fund hχ11
    rw [card_X11_ord_eq_two_mul_X11Pos hD_neg hD_fund hχ11 false,
      Nat.card_eq_fintype_card (α := { x : X11Pos hD_neg hD_fund hχ11 // x.1.ord = false }),
      Fintype.card_subtype] at h1
    have h1c : (TauTrack.GrossZagier.emb1 D : ℂ) * (wK : ℂ) = 4 * (2 * (c0 : ℂ)) := by
      exact_mod_cast h1
    field_simp [hwK_ne]
    linear_combination h1c
  have hc1 : (TauTrack.GrossZagier.emb2 D : ℂ) / 6 = 2 * (c1 : ℂ) / (wK : ℂ) := by
    have h1 := emb2_mul_units_eq hD_neg hD_fund hχ11
    rw [card_X11_ord_eq_two_mul_X11Pos hD_neg hD_fund hχ11 true,
      Nat.card_eq_fintype_card (α := { x : X11Pos hD_neg hD_fund hχ11 // x.1.ord = true }),
      Fintype.card_subtype] at h1
    have h1c : (TauTrack.GrossZagier.emb2 D : ℂ) * (wK : ℂ) = 6 * (2 * (c1 : ℂ)) := by
      exact_mod_cast h1
    field_simp [hwK_ne]
    linear_combination h1c
  have hsum_split :
      ∑ x₁ : X11Pos hD_neg hD_fund hχ11, ∑ x₂ : X11Pos hD_neg hD_fund hχ11,
        ({b ∈ (bimod11 x₁.1.ord x₂.1.ord : Set B11) |
          nrd b = nrdScale11 x₁.1.ord x₂.1.ord * (m : ℚ)}.ncard : ℂ) =
      (c0 : ℂ) ^ 2 * r00 + 2 * (c0 : ℂ) * (c1 : ℂ) * r01 + (c1 : ℂ) ^ 2 * r11 := by
    let f : X11Pos hD_neg hD_fund hχ11 → X11Pos hD_neg hD_fund hχ11 → ℂ := fun x₁ x₂ ↦
      ({b ∈ (bimod11 x₁.1.ord x₂.1.ord : Set B11) |
        nrd b = nrdScale11 x₁.1.ord x₂.1.ord * (m : ℚ)}.ncard : ℂ)
    have hinner : ∀ x₁ : X11Pos hD_neg hD_fund hχ11,
        ∑ x₂ : X11Pos hD_neg hD_fund hχ11, f x₁ x₂ =
          if x₁.1.ord = false then (c0 : ℂ) * r00 + (c1 : ℂ) * r01
          else (c0 : ℂ) * r10 + (c1 : ℂ) * r11 := by
      intro x₁
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ) (fun x₂ : X11Pos hD_neg hD_fund hχ11 ↦ x₂.1.ord = false)]
      have hnot : (Finset.univ.filter fun x₂ : X11Pos hD_neg hD_fund hχ11 ↦ ¬ x₂.1.ord = false) =
          (Finset.univ.filter fun x₂ : X11Pos hD_neg hD_fund hχ11 ↦ x₂.1.ord = true) := by
        ext x₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases x₂.1.ord <;> simp
      rw [hnot]
      cases hx₁ : x₁.1.ord
      · simp only [↓reduceIte]
        have h1 : ∑ x₂ ∈ Finset.univ.filter (fun x₂ : X11Pos hD_neg hD_fund hχ11 ↦ x₂.1.ord = false),
            f x₁ x₂ = (c0 : ℂ) * r00 := by
          rw [Finset.sum_congr rfl (fun x₂ hx₂ ↦ show f x₁ x₂ = r00 by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₂
            simp only [f, hx₁, hx₂, r00]), Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ x₂ ∈ Finset.univ.filter (fun x₂ : X11Pos hD_neg hD_fund hχ11 ↦ x₂.1.ord = true),
            f x₁ x₂ = (c1 : ℂ) * r01 := by
          rw [Finset.sum_congr rfl (fun x₂ hx₂ ↦ show f x₁ x₂ = r01 by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₂
            simp only [f, hx₁, hx₂, r01]), Finset.sum_const, nsmul_eq_mul]
        rw [h1, h2]
      · simp only [Bool.true_eq_false, ↓reduceIte]
        have h1 : ∑ x₂ ∈ Finset.univ.filter (fun x₂ : X11Pos hD_neg hD_fund hχ11 ↦ x₂.1.ord = false),
            f x₁ x₂ = (c0 : ℂ) * r10 := by
          rw [Finset.sum_congr rfl (fun x₂ hx₂ ↦ show f x₁ x₂ = r10 by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₂
            simp only [f, hx₁, hx₂, r10]), Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ x₂ ∈ Finset.univ.filter (fun x₂ : X11Pos hD_neg hD_fund hχ11 ↦ x₂.1.ord = true),
            f x₁ x₂ = (c1 : ℂ) * r11 := by
          rw [Finset.sum_congr rfl (fun x₂ hx₂ ↦ show f x₁ x₂ = r11 by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₂
            simp only [f, hx₁, hx₂, r11]), Finset.sum_const, nsmul_eq_mul]
        rw [h1, h2]
    change ∑ x₁ : X11Pos hD_neg hD_fund hχ11, ∑ x₂ : X11Pos hD_neg hD_fund hχ11, f x₁ x₂ = _
    simp_rw [hinner]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x₁ : X11Pos hD_neg hD_fund hχ11 ↦ x₁.1.ord = false)]
    have hnot : (Finset.univ.filter fun x₁ : X11Pos hD_neg hD_fund hχ11 ↦ ¬ x₁.1.ord = false) =
        (Finset.univ.filter fun x₁ : X11Pos hD_neg hD_fund hχ11 ↦ x₁.1.ord = true) := by
      ext x₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases x₁.1.ord <;> simp
    rw [hnot]
    have h1 : ∑ x₁ ∈ Finset.univ.filter (fun x₁ : X11Pos hD_neg hD_fund hχ11 ↦ x₁.1.ord = false),
        (if x₁.1.ord = false then (c0 : ℂ) * r00 + (c1 : ℂ) * r01 else (c0 : ℂ) * r10 + (c1 : ℂ) * r11) =
        (c0 : ℂ) * ((c0 : ℂ) * r00 + (c1 : ℂ) * r01) := by
      rw [Finset.sum_congr rfl (fun x₁ hx₁ ↦
        show (if x₁.1.ord = false then (c0 : ℂ) * r00 + (c1 : ℂ) * r01 else (c0 : ℂ) * r10 + (c1 : ℂ) * r11) =
          (c0 : ℂ) * r00 + (c1 : ℂ) * r01 by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁; simp [hx₁]),
        Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ x₁ ∈ Finset.univ.filter (fun x₁ : X11Pos hD_neg hD_fund hχ11 ↦ x₁.1.ord = true),
        (if x₁.1.ord = false then (c0 : ℂ) * r00 + (c1 : ℂ) * r01 else (c0 : ℂ) * r10 + (c1 : ℂ) * r11) =
        (c1 : ℂ) * ((c0 : ℂ) * r10 + (c1 : ℂ) * r11) := by
      rw [Finset.sum_congr rfl (fun x₁ hx₁ ↦
        show (if x₁.1.ord = false then (c0 : ℂ) * r00 + (c1 : ℂ) * r01 else (c0 : ℂ) * r10 + (c1 : ℂ) * r11) =
          (c0 : ℂ) * r10 + (c1 : ℂ) * r11 by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁; simp [hx₁]),
        Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2, hr01_10]; ring
  rw [hsum_split]
  simp only [smul_eq_mul]
  push_cast
  rw [hc0, hc1]
  ring

/-! ### Section 4a: Bimodule multiplication, 11-adic `j11` divisibility, and orthogonal splitting -/

private lemma star_mem_O11 (i : Bool) {a : B11} (ha : a ∈ O11 i) : star a ∈ O11 i := by
  cases i
  · obtain ⟨v, rfl⟩ := ha
    refine ⟨![v 0 + v 2, -v 1, -v 2, -v 3], ?_⟩
    ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring
  · obtain ⟨v, rfl⟩ := ha
    refine ⟨![v 0 - v 1 - v 2, -v 1, -v 2, -v 3], ?_⟩
    ext <;> simp [TauTrack.GrossZagier.ofCoord_O2] <;> ring

private lemma star_mem_bimod11 (i j : Bool) {b : B11} (hb : b ∈ bimod11 i j) :
    star b ∈ bimod11 j i := by
  cases i <;> cases j
  · exact star_mem_O11 false hb
  · exact ⟨b, hb, rfl⟩
  · rcases hb with ⟨x, hx, rfl⟩
    change star (star x) ∈ I12_11
    rwa [star_star]
  · exact star_mem_O11 true hb

private lemma O11_mul_bimod11 (i j : Bool) {a b : B11} (ha : a ∈ O11 i) (hb : b ∈ bimod11 i j) :
    a * b ∈ bimod11 i j := by
  cases i <;> cases j
  · exact O1.mul_mem ha hb
  · exact O1_mul_mem_I12_11 ha hb
  · rcases hb with ⟨x, hx, rfl⟩
    refine ⟨x * star a, I12_11_mul_O2 hx (star_mem_O11 true ha), ?_⟩
    change star (x * star a) = a * star x
    rw [star_mul, star_star]
  · exact O2.mul_mem ha hb

private lemma bimod11_mul_O11 (i j : Bool) {b a : B11} (hb : b ∈ bimod11 i j) (ha : a ∈ O11 j) :
    b * a ∈ bimod11 i j := by
  have h := O11_mul_bimod11 j i (star_mem_O11 j ha) (star_mem_bimod11 i j hb)
  have h2 := star_mem_bimod11 j i h
  rwa [star_mul, star_star, star_star] at h2

private lemma two_smul_O1_le_I12_11 {x : B11} (hx : x ∈ O1) : (2 : ℚ) • x ∈ I12_11 := by
  obtain ⟨v, rfl⟩ := hx
  refine ⟨![v 0 + v 2 + v 3, -2 * v 2, -2 * v 3, v 1 + v 2 + v 3], ?_⟩
  ext <;> simp [ofCoord_I12_11, TauTrack.GrossZagier.ofCoord_O1] <;> ring

private lemma j11_mem_O11 (i : Bool) : j11 ∈ O11 i := by
  cases i
  · exact ⟨![-1, 0, 2, 0], by ext <;> simp [j11, TauTrack.GrossZagier.ofCoord_O1]⟩
  · exact ⟨![0, -1, 1, 1], by ext <;> simp [j11, TauTrack.GrossZagier.ofCoord_O2] <;> ring⟩

private lemma nrd_bimod11_int (i j : Bool) {b : B11} (hb : b ∈ bimod11 i j) :
    ∃ k : ℤ, nrd b = nrdScale11 i j * (k : ℚ) := by
  cases i <;> cases j
  · obtain ⟨k, hk⟩ := nrd_O11_int false hb
    exact ⟨k, by rw [hk]; simp [nrdScale11]⟩
  · obtain ⟨v, rfl⟩ := hb
    refine ⟨2 * v 0 ^ 2 + 2 * v 1 ^ 2 + 2 * v 2 ^ 2 + 2 * v 3 ^ 2 +
        v 0 * v 1 + 2 * v 0 * v 2 + v 1 * v 2 + 2 * v 1 * v 3 + v 2 * v 3, ?_⟩
    simp [nrd, ofCoord_I12_11, nrdScale11]; ring
  · rcases hb with ⟨x, hx, rfl⟩
    obtain ⟨v, rfl⟩ := hx
    refine ⟨2 * v 0 ^ 2 + 2 * v 1 ^ 2 + 2 * v 2 ^ 2 + 2 * v 3 ^ 2 +
        v 0 * v 1 + 2 * v 0 * v 2 + v 1 * v 2 + 2 * v 1 * v 3 + v 2 * v 3, ?_⟩
    change nrd (star (ofCoord basisI12_11 v)) = _
    simp [nrd, ofCoord_I12_11, nrdScale11]; ring
  · obtain ⟨k, hk⟩ := nrd_O11_int true hb
    exact ⟨k, by rw [hk]; simp [nrdScale11]⟩

private lemma commutator_mul_invB11_j11_mem_O11 (i : Bool) {x y : B11}
    (hx : x ∈ O11 i) (hy : y ∈ O11 i) :
    (x * y - y * x) * invB11 j11 ∈ O11 i := by
  cases i
  · obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    refine ⟨![u 3 * v 1 - u 1 * v 3, u 1 * v 2 - u 2 * v 1, 0, u 3 * v 2 - u 2 * v 3], ?_⟩
    rw [invB11_j11_eq]
    ext <;> simp [TauTrack.GrossZagier.ofCoord_O1, j11] <;> ring
  · obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    refine ⟨![u 1 * v 3 - u 3 * v 1 + u 2 * v 3 - u 3 * v 2,
      (u 1 + u 3) * (v 2 + v 3) - (u 2 + u 3) * (v 1 + v 3) - (u 3 * v 2 - u 2 * v 3),
      u 2 * v 3 - u 3 * v 2, u 3 * v 2 - u 2 * v 3], ?_⟩
    rw [invB11_j11_eq]
    ext <;> simp [TauTrack.GrossZagier.ofCoord_O2, j11] <;> ring

private lemma dvd11_of_sq_add_sq {a b : ℤ} (h : (11 : ℤ) ∣ a ^ 2 + b ^ 2) :
    (11 : ℤ) ∣ a ∧ (11 : ℤ) ∣ b := by
  have hz : ((a : ZMod 11) ^ 2 + (b : ZMod 11) ^ 2) = 0 := by
    rw [← Int.cast_pow, ← Int.cast_pow, ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h
  have h0 : ∀ x y : ZMod 11, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  obtain ⟨ha, hb⟩ := h0 (a : ZMod 11) (b : ZMod 11) hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 11).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 11).mp hb⟩

private lemma dvd11_of_sq_add_mul_add_sq {a b : ℤ} (h : (11 : ℤ) ∣ a ^ 2 + a * b + b ^ 2) :
    (11 : ℤ) ∣ a ∧ (11 : ℤ) ∣ b := by
  have hz : ((a : ZMod 11) ^ 2 + (a : ZMod 11) * (b : ZMod 11) + (b : ZMod 11) ^ 2) = 0 := by
    rw [← Int.cast_pow, ← Int.cast_pow, ← Int.cast_mul, ← Int.cast_add, ← Int.cast_add,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h
  have h0 : ∀ x y : ZMod 11, x ^ 2 + x * y + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  obtain ⟨ha, hb⟩ := h0 (a : ZMod 11) (b : ZMod 11) hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 11).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 11).mp hb⟩

private lemma mul_invB11_j11_mem_O1_of_dvd {x : B11} (hx : x ∈ O1)
    {k : ℤ} (hk : nrd x = (k : ℚ)) (h11 : (11 : ℤ) ∣ k) :
    x * invB11 j11 ∈ O1 := by
  obtain ⟨v, rfl⟩ := hx
  have hk_eq : k = v 0 ^ 2 + v 0 * v 2 + 3 * v 2 ^ 2 + v 1 ^ 2 + v 1 * v 3 + 3 * v 3 ^ 2 := by
    have hq : (k : ℚ) = ((v 0 ^ 2 + v 0 * v 2 + 3 * v 2 ^ 2 +
        v 1 ^ 2 + v 1 * v 3 + 3 * v 3 ^ 2 : ℤ) : ℚ) := by
      rw [← hk]; simp [nrd, TauTrack.GrossZagier.ofCoord_O1]; ring
    exact_mod_cast hq
  have hsq : (11 : ℤ) ∣ (2 * v 0 + v 2) ^ 2 + (2 * v 1 + v 3) ^ 2 := by
    have : (2 * v 0 + v 2) ^ 2 + (2 * v 1 + v 3) ^ 2 = 4 * k - 11 * (v 2 ^ 2 + v 3 ^ 2) := by
      rw [hk_eq]; ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right h11 4) (dvd_mul_right 11 _)
  obtain ⟨⟨q2, hq2⟩, ⟨q3, hq3⟩⟩ := dvd11_of_sq_add_sq hsq
  have hq0 : (11 : ℤ) ∣ v 0 + 6 * v 2 := ⟨6 * q2 - v 0, by linarith⟩
  have hq1 : (11 : ℤ) ∣ v 1 + 6 * v 3 := ⟨6 * q3 - v 1, by linarith⟩
  obtain ⟨p0, hp0⟩ := hq0
  obtain ⟨p1, hp1⟩ := hq1
  refine ⟨![p0, p1, -q2, -q3], ?_⟩
  have hp0q : (p0 : ℚ) = ((v 0 : ℚ) + 6 * (v 2 : ℚ)) / 11 := by
    have : (11 : ℚ) * (p0 : ℚ) = (v 0 : ℚ) + 6 * (v 2 : ℚ) := by exact_mod_cast hp0.symm
    linarith
  have hp1q : (p1 : ℚ) = ((v 1 : ℚ) + 6 * (v 3 : ℚ)) / 11 := by
    have : (11 : ℚ) * (p1 : ℚ) = (v 1 : ℚ) + 6 * (v 3 : ℚ) := by exact_mod_cast hp1.symm
    linarith
  have hq2q : (q2 : ℚ) = (2 * (v 0 : ℚ) + (v 2 : ℚ)) / 11 := by
    have : (11 : ℚ) * (q2 : ℚ) = 2 * (v 0 : ℚ) + (v 2 : ℚ) := by exact_mod_cast hq2.symm
    linarith
  have hq3q : (q3 : ℚ) = (2 * (v 1 : ℚ) + (v 3 : ℚ)) / 11 := by
    have : (11 : ℚ) * (q3 : ℚ) = 2 * (v 1 : ℚ) + (v 3 : ℚ) := by exact_mod_cast hq3.symm
    linarith
  rw [invB11_j11_eq]
  ext <;> simp [TauTrack.GrossZagier.ofCoord_O1, j11, hp0q, hp1q, hq2q, hq3q] <;> ring

private lemma mul_invB11_j11_mem_O2_of_dvd {x : B11} (hx : x ∈ O2)
    {k : ℤ} (hk : nrd x = (k : ℚ)) (h11 : (11 : ℤ) ∣ k) :
    x * invB11 j11 ∈ O2 := by
  obtain ⟨v, rfl⟩ := hx
  have hk_eq : k = v 0 ^ 2 - v 0 * v 1 - v 0 * v 2 + v 1 ^ 2 + v 1 * v 2 + v 1 * v 3 +
      4 * v 2 ^ 2 + 4 * v 2 * v 3 + 4 * v 3 ^ 2 := by
    have hq : (k : ℚ) = ((v 0 ^ 2 - v 0 * v 1 - v 0 * v 2 + v 1 ^ 2 + v 1 * v 2 + v 1 * v 3 +
        4 * v 2 ^ 2 + 4 * v 2 * v 3 + 4 * v 3 ^ 2 : ℤ) : ℚ) := by
      rw [← hk]; simp [nrd, TauTrack.GrossZagier.ofCoord_O2]; ring
    exact_mod_cast hq
  set w2 : ℤ := -v 0 - v 1 - v 3
  set w3 : ℤ := -v 0 + 2 * v 1 + v 2 + v 3
  have hcong : (11 : ℤ) ∣ 4 * (w2 ^ 2 + w2 * w3 + w3 ^ 2) - k := by
    refine ⟨v 0 ^ 2 - v 0 * v 1 - v 0 * v 2 + v 1 ^ 2 + v 1 * v 2 + v 1 * v 3, ?_⟩
    dsimp only [w2, w3]; rw [hk_eq]; ring
  have h4dvd : (11 : ℤ) ∣ 4 * (w2 ^ 2 + w2 * w3 + w3 ^ 2) := by
    have : 4 * (w2 ^ 2 + w2 * w3 + w3 ^ 2) = (4 * (w2 ^ 2 + w2 * w3 + w3 ^ 2) - k) + k := by ring
    rw [this]; exact dvd_add hcong h11
  have hdvd : (11 : ℤ) ∣ w2 ^ 2 + w2 * w3 + w3 ^ 2 :=
    (Int.isCoprime_iff_gcd_eq_one.mpr (by decide : Int.gcd 11 4 = 1)).dvd_of_dvd_mul_left h4dvd
  obtain ⟨⟨q2, hq2⟩, ⟨q3, hq3⟩⟩ := dvd11_of_sq_add_mul_add_sq hdvd
  have hq0 : (11 : ℤ) ∣ -v 1 + 7 * v 2 + 3 * v 3 :=
    ⟨7 * q3 + 4 * q2 + v 0 - v 1, by dsimp only [w2, w3] at hq2 hq3; linarith⟩
  have hq1 : (11 : ℤ) ∣ v 0 - v 1 + 3 * v 2 - 4 * v 3 :=
    ⟨3 * q3 - 4 * q2 - v 1 - v 3, by dsimp only [w2, w3] at hq2 hq3; linarith⟩
  obtain ⟨p0, hp0⟩ := hq0
  obtain ⟨p1, hp1⟩ := hq1
  refine ⟨![p0, p1, q2, q3], ?_⟩
  have hp0q : (p0 : ℚ) = (-(v 1 : ℚ) + 7 * (v 2 : ℚ) + 3 * (v 3 : ℚ)) / 11 := by
    have : (11 : ℚ) * (p0 : ℚ) = -(v 1 : ℚ) + 7 * (v 2 : ℚ) + 3 * (v 3 : ℚ) := by
      exact_mod_cast hp0.symm
    linarith
  have hp1q : (p1 : ℚ) = ((v 0 : ℚ) - (v 1 : ℚ) + 3 * (v 2 : ℚ) - 4 * (v 3 : ℚ)) / 11 := by
    have : (11 : ℚ) * (p1 : ℚ) = (v 0 : ℚ) - (v 1 : ℚ) + 3 * (v 2 : ℚ) - 4 * (v 3 : ℚ) := by
      exact_mod_cast hp1.symm
    linarith
  have hq2q : (q2 : ℚ) = (-(v 0 : ℚ) - (v 1 : ℚ) - (v 3 : ℚ)) / 11 := by
    have : (11 : ℚ) * (q2 : ℚ) = -(v 0 : ℚ) - (v 1 : ℚ) - (v 3 : ℚ) := by
      exact_mod_cast hq2.symm
    linarith
  have hq3q : (q3 : ℚ) = (-(v 0 : ℚ) + 2 * (v 1 : ℚ) + (v 2 : ℚ) + (v 3 : ℚ)) / 11 := by
    have : (11 : ℚ) * (q3 : ℚ) = -(v 0 : ℚ) + 2 * (v 1 : ℚ) + (v 2 : ℚ) + (v 3 : ℚ) := by
      exact_mod_cast hq3.symm
    linarith
  rw [invB11_j11_eq]
  ext <;> simp [TauTrack.GrossZagier.ofCoord_O2, j11, hp0q, hp1q, hq2q, hq3q] <;> ring

private lemma mul_invB11_j11_mem_bimod11_of_dvd (i j : Bool) {x : B11} (hx : x ∈ bimod11 i j)
    {k : ℤ} (hk : nrd x = nrdScale11 i j * (k : ℚ)) (h11 : (11 : ℤ) ∣ k) :
    x * invB11 j11 ∈ bimod11 i j := by
  cases i <;> cases j
  · simp only [nrdScale11, ↓reduceIte, one_mul] at hk
    exact mul_invB11_j11_mem_O1_of_dvd hx hk h11
  · simp only [nrdScale11, Bool.false_eq_true, ↓reduceIte] at hk
    have hyO1 : x * invB11 j11 ∈ O1 :=
      mul_invB11_j11_mem_O1_of_dvd (I12_11_le_O1 hx) (k := 2 * k) (by push_cast; linarith)
        (dvd_mul_of_dvd_right h11 2)
    have h11y : (11 : ℚ) • (x * invB11 j11) ∈ I12_11 := by
      have heq : (11 : ℚ) • (x * invB11 j11) = -(x * j11) := by
        rw [invB11_j11_eq, Algebra.mul_smul_comm, smul_smul]; norm_num
      rw [heq]
      exact I12_11.neg_mem (I12_11_mul_O2 hx (j11_mem_O11 true))
    have h2y : (2 : ℚ) • (x * invB11 j11) ∈ I12_11 := two_smul_O1_le_I12_11 hyO1
    have h1 : x * invB11 j11 = (11 : ℚ) • (x * invB11 j11) - (5 : ℤ) • ((2 : ℚ) • (x * invB11 j11)) := by
      rw [← Int.cast_smul_eq_zsmul ℚ 5]; ext <;> simp <;> ring
    rw [h1]
    exact I12_11.sub_mem h11y (I12_11.zsmul_mem h2y 5)
  · rcases hx with ⟨z, hz, rfl⟩
    simp only [nrdScale11, Bool.true_eq_false, ↓reduceIte] at hk
    have hnz : nrd z = 2 * (k : ℚ) := by
      have hst : nrd (star z) = nrd z := by simp [nrd]
      exact hst.symm.trans hk
    have hz_j : z * invB11 j11 ∈ I12_11 := by
      have hyO1 : z * invB11 j11 ∈ O1 :=
        mul_invB11_j11_mem_O1_of_dvd (I12_11_le_O1 hz) (k := 2 * k) (by push_cast; linarith)
          (dvd_mul_of_dvd_right h11 2)
      have h11y : (11 : ℚ) • (z * invB11 j11) ∈ I12_11 := by
        have heq : (11 : ℚ) • (z * invB11 j11) = -(z * j11) := by
          rw [invB11_j11_eq, Algebra.mul_smul_comm, smul_smul]; norm_num
        rw [heq]
        exact I12_11.neg_mem (I12_11_mul_O2 hz (j11_mem_O11 true))
      have h2y : (2 : ℚ) • (z * invB11 j11) ∈ I12_11 := two_smul_O1_le_I12_11 hyO1
      have h1 : z * invB11 j11 = (11 : ℚ) • (z * invB11 j11) - (5 : ℤ) • ((2 : ℚ) • (z * invB11 j11)) := by
        rw [← Int.cast_smul_eq_zsmul ℚ 5]; ext <;> simp <;> ring
      rw [h1]
      exact I12_11.sub_mem h11y (I12_11.zsmul_mem h2y 5)
    have hjz : j11Conj (z * invB11 j11) ∈ I12_11 :=
      j11Conj_R11 true (show z * invB11 j11 ∈ R11 true from hz_j)
    refine ⟨-j11Conj (z * invB11 j11), I12_11.neg_mem hjz, ?_⟩
    change star (-j11Conj (z * invB11 j11)) = star z * invB11 j11
    rw [j11Conj_eq_conjB11]
    change star (-(j11 * (z * invB11 j11) * invB11 j11)) = star z * invB11 j11
    rw [invB11_j11_eq]
    ext <;> simp [j11] <;> ring
  · simp only [nrdScale11, ↓reduceIte, one_mul] at hk
    exact mul_invB11_j11_mem_O2_of_dvd hx hk h11

private lemma bimod11_mul_bimod11_le (i j k : Bool) {a b : B11}
    (ha : a ∈ bimod11 i j) (hb : b ∈ bimod11 j k) : a * b ∈ bimod11 i k := by
  cases i <;> cases j <;> cases k
  · exact O1.mul_mem ha hb
  · exact O1_mul_mem_I12_11 ha hb
  · rcases hb with ⟨y, hy, rfl⟩
    have h := I12_11_mul_star_I12_11_div2 ha hy
    have h2 : a * star y = (2 : ℤ) • ((1 / 2 : ℚ) • (a * star y)) := by
      rw [← Int.cast_smul_eq_zsmul ℚ 2]; ext <;> simp
    change a * star y ∈ O1
    rw [h2]; exact O1.zsmul_mem h 2
  · exact I12_11_mul_O2 ha hb
  · exact bimod11_mul_O11 true false ha hb
  · rcases ha with ⟨x, hx, rfl⟩
    change star x * b ∈ O2
    rw [← mul_mem_I12_11_iff_mem_O2]
    intro w hw
    have h1 := I12_11_mul_star_I12_11_div2 hw hx
    have h2 : w * (star x * b) = ((1 / 2 : ℚ) • (w * star x)) * ((2 : ℚ) • b) := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]; norm_num; rw [mul_assoc]
    rw [h2]
    exact O1_mul_mem_I12_11 h1 (two_smul_O1_le_I12_11 (I12_11_le_O1 hb))
  · exact O11_mul_bimod11 true false ha hb
  · exact O2.mul_mem ha hb

private lemma two_smul_mem_bimod11_of_R11_mul_le (i j : Bool) {g : B11}
    (h : (R11 j).map (AddMonoidHom.mulRight g) ≤ R11 i) :
    (2 : ℚ) • g ∈ bimod11 j i := by
  cases i <;> cases j
  · have hg : g ∈ O1 := h ⟨1, O1.one_mem, one_mul g⟩
    have : (2 : ℚ) • g = (2 : ℤ) • g := by rw [← Int.cast_smul_eq_zsmul ℚ 2]; norm_num
    rw [this]; exact O1.zsmul_mem hg 2
  · let e1 : B11 := ofCoord basisI12_11 ![0, 1, 0, 0]
    let e2 : B11 := ofCoord basisI12_11 ![0, 0, 1, 0]
    have he1 : e1 ∈ I12_11 := ⟨![0, 1, 0, 0], rfl⟩
    have he2 : e2 ∈ I12_11 := ⟨![0, 0, 1, 0], rfl⟩
    have h1 : e1 * g ∈ O1 := h ⟨e1, he1, rfl⟩
    have h12 : (e1 - e2) * g ∈ O1 := h ⟨e1 - e2, I12_11.sub_mem he1 he2, rfl⟩
    have hmul : star (e1 - e2) * ((e1 - e2) * g) - star e1 * (e1 * g) = (2 : ℚ) • g := by
      have hs : star (e1 - e2) * (e1 - e2) - star e1 * e1 = (⟨2, 0, 0, 0⟩ : B11) := by
        ext <;> simp [e1, e2, ofCoord_I12_11] <;> norm_num
      calc star (e1 - e2) * ((e1 - e2) * g) - star e1 * (e1 * g)
          = (star (e1 - e2) * (e1 - e2) - star e1 * e1) * g := by
            rw [← mul_assoc, ← mul_assoc, ← sub_mul]
        _ = (⟨2, 0, 0, 0⟩ : B11) * g := by rw [hs]
        _ = (2 : ℚ) • g := by ext <;> simp
    rw [← hmul]
    exact (bimod11 true false).sub_mem
      (bimod11_mul_O11 true false (star_mem_bimod11 false true (I12_11.sub_mem he1 he2)) h12)
      (bimod11_mul_O11 true false (star_mem_bimod11 false true he1) h1)
  · have hg : g ∈ I12_11 := h ⟨1, O1.one_mem, one_mul g⟩
    have : (2 : ℚ) • g = (2 : ℤ) • g := by rw [← Int.cast_smul_eq_zsmul ℚ 2]; norm_num
    rw [this]; exact I12_11.zsmul_mem hg 2
  · have hg : g ∈ O2 := (mul_mem_I12_11_iff_mem_O2 g).mp fun a ha ↦ h ⟨a, ha, rfl⟩
    have : (2 : ℚ) • g = (2 : ℤ) • g := by rw [← Int.cast_smul_eq_zsmul ℚ 2]; norm_num
    rw [this]; exact O2.zsmul_mem hg 2

private lemma not_dvd11_nrd_two_smul_of_idealProd11 {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hnot_sq : ¬ IsSquare (D : ZMod 11))
    {i j : Bool} {φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11} (hφ : φ (omegaD D) ∈ O11 i)
    {𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}
    (h𝔞_not11 : ¬ (𝔞 ≤ Ideal.span {((11 : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}))
    {g : B11} (hL_eq : idealProd11 φ (R11 i) 𝔞 = (R11 j).map (AddMonoidHom.mulRight g)) :
    ∀ k : ℤ, nrd ((2 : ℚ) • g) = nrdScale11 j i * (k : ℚ) → ¬ (11 : ℤ) ∣ k := by
  intro k hk h11
  have hL_le : (R11 j).map (AddMonoidHom.mulRight g) ≤ R11 i := by
    rw [← hL_eq]
    exact idealProd11_le φ
      (fun γ z hz ↦ (mul_mem_R11_iff i _).mpr (algHom_mem_O11 hD_neg hD_fund i φ hφ γ) z hz) 𝔞
  have h2g : (2 : ℚ) • g ∈ bimod11 j i := two_smul_mem_bimod11_of_R11_mul_le i j hL_le
  have h2g_j : ((2 : ℚ) • g) * invB11 j11 ∈ bimod11 j i :=
    mul_invB11_j11_mem_bimod11_of_dvd j i h2g hk h11
  apply h𝔞_not11
  intro γ hγ
  apply mem_span_eleven_of_eleven_dvd_norm hD_neg hD_fund hnot_sq γ
  let z : B11 := if i then (⟨2, 0, 0, 0⟩ : B11) else 1
  have hz_mem : z ∈ R11 i := by
    cases i
    · exact O1.one_mem
    · exact ⟨![1, 0, 0, 0], by ext <;> simp [z, ofCoord_I12_11]⟩
  have hzγ_mem : z * φ γ.1 ∈ (R11 j).map (AddMonoidHom.mulRight g) := by
    rw [← hL_eq]
    exact AddSubgroup.subset_closure ⟨z, hz_mem, γ, hγ, rfl⟩
  rcases hzγ_mem with ⟨a, ha, ha_eq⟩
  have h2zγ_j : (2 : ℚ) • (z * φ γ.1) * invB11 j11 ∈ bimod11 false i := by
    have ha_eq' : a * g = z * φ γ.1 := ha_eq
    have heq : (2 : ℚ) • (z * φ γ.1) * invB11 j11 = a * (((2 : ℚ) • g) * invB11 j11) := by
      rw [← ha_eq', ← Algebra.mul_smul_comm, mul_assoc]
    rw [heq]
    have ha_bim : a ∈ bimod11 false j := by cases j <;> exact ha
    exact bimod11_mul_bimod11_le false j i ha_bim h2g_j
  obtain ⟨m, hm⟩ := nrd_bimod11_int false i h2zγ_j
  have hnr_eq : nrd ((2 : ℚ) • (z * φ γ.1) * invB11 j11) =
      (4 * nrd z / 11) * (γ.1.re ^ 2 - (D : ℚ) * γ.1.im ^ 2) := by
    rw [nrd_mul_B11, show nrd ((2 : ℚ) • (z * φ γ.1)) = 4 * nrd z * nrd (φ γ.1) by
      rw [show nrd ((2 : ℚ) • (z * φ γ.1)) = 4 * nrd (z * φ γ.1) by simp [nrd]; ring, nrd_mul_B11]; ring]
    rw [nrd_algHom_B11 hD_neg φ γ.1, invB11_j11_eq,
      show nrd ((-1 / 11 : ℚ) • j11) = 1 / 11 by simp [nrd, j11]; norm_num]
    ring
  have h4γ_int : ∃ t : ℤ, 4 * (γ.1.re ^ 2 - (D : ℚ) * γ.1.im ^ 2) = (t : ℚ) := by
    obtain ⟨u, v, huv⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund γ.1).mp γ.2
    exact ⟨(2 * u + v * D) ^ 2 - D * v ^ 2, by rw [huv]; simp [omegaD]; ring⟩
  obtain ⟨t, ht⟩ := h4γ_int
  rw [ht, Rat.num_intCast]
  cases i
  · simp only [z, Bool.false_eq_true, ↓reduceIte, nrdScale11] at hnr_eq hm
    have hnz1 : nrd (1 : B11) = 1 := by simp [nrd]
    rw [hnz1, mul_one] at hnr_eq
    have hq : ((t : ℤ) : ℚ) = ((11 * m : ℤ) : ℚ) := by push_cast; linarith
    have hz_eq : t = 11 * m := by exact_mod_cast hq
    exact ⟨m, hz_eq⟩
  · simp only [z, ↓reduceIte, nrdScale11, Bool.false_eq_true] at hnr_eq hm
    have hnz2 : nrd (⟨2, 0, 0, 0⟩ : B11) = 4 := by simp [nrd]; norm_num
    rw [hnz2] at hnr_eq
    have hq : ((4 * t : ℤ) : ℚ) = ((22 * m : ℤ) : ℚ) := by push_cast; linarith
    have hz_eq : 4 * t = 22 * m := by exact_mod_cast hq
    have h11_4t : (11 : ℤ) ∣ 4 * t := ⟨2 * m, by linarith⟩
    exact (Int.isCoprime_iff_gcd_eq_one.mpr (by decide : Int.gcd 11 4 = 1)).dvd_of_dvd_mul_left h11_4t

/-- For any two optimal embeddings in the SAME `Cl(K)`-orbit `X11Pos` and any `b ∈ bimod11 i₁ i₂`,
the anti-intertwining part `c₂' = φ₁(ω) * b - b * φ₂(ω)` is divisible on the right by `j11`
inside `bimod11 i₁ i₂`. -/
private lemma antiIntertwine_mul_invB11_j11_mem_bimod11 {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {i₁ i₂ : Bool} {φ₁ : Emb11 D i₁} {φ₂ : Emb11 D i₂}
    (hx₁ : (⟦⟨i₁, φ₁⟩⟧ : X11 D) ∈ X11Pos hD_neg hD_fund hχ11)
    (hx₂ : (⟦⟨i₂, φ₂⟩⟧ : X11 D) ∈ X11Pos hD_neg hD_fund hχ11)
    {b : B11} (hb : b ∈ bimod11 i₁ i₂) :
    (φ₁.1 (omegaD D) * b - b * φ₂.1 (omegaD D)) * invB11 j11 ∈ bimod11 i₁ i₂ := by
  have hnot_sq : ¬ IsSquare (D : ZMod 11) := not_isSquare_zmod11_of_chiD_neg_one hD_fund hχ11
  set c2' := φ₁.1 (omegaD D) * b - b * φ₂.1 (omegaD D)
  have hc2'_mem : c2' ∈ bimod11 i₁ i₂ :=
    (bimod11 i₁ i₂).sub_mem
      (O11_mul_bimod11 i₁ i₂ φ₁.2 hb)
      (bimod11_mul_O11 i₁ i₂ hb φ₂.2)
  obtain ⟨k, hk⟩ := nrd_bimod11_int i₁ i₂ hc2'_mem
  suffices h11 : (11 : ℤ) ∣ k from mul_invB11_j11_mem_bimod11_of_dvd i₁ i₂ hc2'_mem hk h11
  obtain ⟨A₁, hA₁⟩ := hx₁
  obtain ⟨A₂, hA₂⟩ := hx₂
  obtain ⟨𝔞₁, rfl, h𝔞₁_not11⟩ := exists_classGroup_rep_not_le_eleven hD_neg hD_fund A₁
  obtain ⟨𝔞₂, rfl, h𝔞₂_not11⟩ := exists_classGroup_rep_not_le_eleven hD_neg hD_fund A₂
  have h𝔞₁_ne : 𝔞₁.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞₁.2
  have h𝔞₂_ne : 𝔞₂.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞₂.2
  obtain ⟨p₀, hp₀⟩ := Quotient.exists_rep (baseX11 hD_neg hD_fund hχ11)
  rcases p₀ with ⟨i₀, φ₀⟩
  rw [← hp₀, clKAct11_mk0] at hA₁ hA₂
  obtain ⟨j₁, g₁, hg₁, hL₁, hφ₁'⟩ := idealProd11_rep hD_neg hD_fund i₀ φ₀.1 φ₀.2 𝔞₁.1 h𝔞₁_ne
  obtain ⟨j₂, g₂, hg₂, hL₂, hφ₂'⟩ := idealProd11_rep hD_neg hD_fund i₀ φ₀.1 φ₀.2 𝔞₂.1 h𝔞₂_ne
  rw [idealAct11_eq_of_rep hD_neg hD_fund 𝔞₁.1 h𝔞₁_ne φ₀.2 hg₁ hL₁ hφ₁'] at hA₁
  rw [idealAct11_eq_of_rep hD_neg hD_fund 𝔞₂.1 h𝔞₂_ne φ₀.2 hg₂ hL₂ hφ₂'] at hA₂
  obtain ⟨hj₁, u₁, hu₁⟩ := Quotient.exact hA₁
  obtain ⟨hj₂, u₂, hu₂⟩ := Quotient.exact hA₂
  dsimp only at hj₁ hj₂ u₁ u₂ hu₁ hu₂
  subst hj₁; subst hj₂
  let h₁ : B11 := (u₁.1 : B11) * g₁
  let h₂ : B11 := (u₂.1 : B11) * g₂
  have hu₁_ne : (u₁.1 : B11) ≠ 0 := unit_O11_ne_zero j₁ u₁
  have hu₂_ne : (u₂.1 : B11) ≠ 0 := unit_O11_ne_zero j₂ u₂
  have hh₁_ne : h₁ ≠ 0 := fun h0 ↦ hg₁ (by
    have := congrArg (invB11 (u₁.1 : B11) * ·) h0
    rwa [← mul_assoc, invB11_mul hu₁_ne, one_mul, mul_zero] at this)
  have hh₂_ne : h₂ ≠ 0 := fun h0 ↦ hg₂ (by
    have := congrArg (invB11 (u₂.1 : B11) * ·) h0
    rwa [← mul_assoc, invB11_mul hu₂_ne, one_mul, mul_zero] at this)
  have hφ₁_eq : φ₁.1 (omegaD D) = h₁ * φ₀.1 (omegaD D) * invB11 h₁ := by
    have hz := hu₁ (omegaD D)
    change φ₁.1 (omegaD D) = (u₁.1 : B11) * (g₁ * φ₀.1 (omegaD D) * invB11 g₁) * invB11 (u₁.1 : B11) at hz
    have hinv : invB11 h₁ = invB11 g₁ * invB11 (u₁.1 : B11) := by
      have hmul : h₁ * (invB11 g₁ * invB11 (u₁.1 : B11)) = 1 := by
        dsimp only [h₁]
        rw [mul_assoc, ← mul_assoc g₁, mul_invB11 hg₁, one_mul, mul_invB11 hu₁_ne]
      have := congrArg (invB11 h₁ * ·) hmul
      rw [← mul_assoc, invB11_mul hh₁_ne, one_mul, mul_one] at this
      exact this.symm
    rw [hz, hinv]; dsimp only [h₁]; simp only [mul_assoc]
  have hφ₂_eq : φ₂.1 (omegaD D) = h₂ * φ₀.1 (omegaD D) * invB11 h₂ := by
    have hz := hu₂ (omegaD D)
    change φ₂.1 (omegaD D) = (u₂.1 : B11) * (g₂ * φ₀.1 (omegaD D) * invB11 g₂) * invB11 (u₂.1 : B11) at hz
    have hinv : invB11 h₂ = invB11 g₂ * invB11 (u₂.1 : B11) := by
      have hmul : h₂ * (invB11 g₂ * invB11 (u₂.1 : B11)) = 1 := by
        dsimp only [h₂]
        rw [mul_assoc, ← mul_assoc g₂, mul_invB11 hg₂, one_mul, mul_invB11 hu₂_ne]
      have := congrArg (invB11 h₂ * ·) hmul
      rw [← mul_assoc, invB11_mul hh₂_ne, one_mul, mul_one] at this
      exact this.symm
    rw [hz, hinv]; dsimp only [h₂]; simp only [mul_assoc]
  have hL₁_le : (R11 j₁).map (AddMonoidHom.mulRight g₁) ≤ R11 i₀ := by
    rw [← hL₁]; exact idealProd11_le φ₀.1
      (fun γ z hz ↦ (mul_mem_R11_iff i₀ _).mpr (algHom_mem_O11 hD_neg hD_fund i₀ φ₀.1 φ₀.2 γ) z hz) 𝔞₁.1
  have hL₂_le : (R11 j₂).map (AddMonoidHom.mulRight g₂) ≤ R11 i₀ := by
    rw [← hL₂]; exact idealProd11_le φ₀.1
      (fun γ z hz ↦ (mul_mem_R11_iff i₀ _).mpr (algHom_mem_O11 hD_neg hD_fund i₀ φ₀.1 φ₀.2 γ) z hz) 𝔞₂.1
  have h2h₁ : (2 : ℚ) • h₁ ∈ bimod11 j₁ i₀ := by
    rw [show (2 : ℚ) • h₁ = (u₁.1 : B11) * ((2 : ℚ) • g₁) by
      dsimp only [h₁]; rw [Algebra.mul_smul_comm]]
    exact O11_mul_bimod11 j₁ i₀ u₁.1.2 (two_smul_mem_bimod11_of_R11_mul_le i₀ j₁ hL₁_le)
  have h2h₂ : (2 : ℚ) • h₂ ∈ bimod11 j₂ i₀ := by
    rw [show (2 : ℚ) • h₂ = (u₂.1 : B11) * ((2 : ℚ) • g₂) by
      dsimp only [h₂]; rw [Algebra.mul_smul_comm]]
    exact O11_mul_bimod11 j₂ i₀ u₂.1.2 (two_smul_mem_bimod11_of_R11_mul_le i₀ j₂ hL₂_le)
  obtain ⟨k₁, hk₁⟩ := nrd_bimod11_int j₁ i₀ h2h₁
  obtain ⟨k₂, hk₂⟩ := nrd_bimod11_int j₂ i₀ h2h₂
  have hk₁_not11 : ¬ (11 : ℤ) ∣ k₁ := by
    apply not_dvd11_nrd_two_smul_of_idealProd11 hD_neg hD_fund hnot_sq φ₀.2 h𝔞₁_not11 hL₁ k₁
    have : nrd ((2 : ℚ) • h₁) = nrd ((2 : ℚ) • g₁) := by
      dsimp only [h₁]
      rw [← Algebra.mul_smul_comm, nrd_mul_B11, nrd_unit_O11 j₁ u₁, one_mul]
    rw [← this, hk₁]
  have hk₂_not11 : ¬ (11 : ℤ) ∣ k₂ := by
    apply not_dvd11_nrd_two_smul_of_idealProd11 hD_neg hD_fund hnot_sq φ₀.2 h𝔞₂_not11 hL₂ k₂
    have : nrd ((2 : ℚ) • h₂) = nrd ((2 : ℚ) • g₂) := by
      dsimp only [h₂]
      rw [← Algebra.mul_smul_comm, nrd_mul_B11, nrd_unit_O11 j₂ u₂, one_mul]
    rw [← this, hk₂]
  let y : B11 := star ((2 : ℚ) • h₁) * b * ((2 : ℚ) • h₂)
  have hy_O : y ∈ O11 i₀ := by
    have hy_bim : y ∈ bimod11 i₀ i₀ :=
      bimod11_mul_bimod11_le i₀ j₂ i₀
        (bimod11_mul_bimod11_le i₀ j₁ j₂ (star_mem_bimod11 j₁ i₀ h2h₁) hb) h2h₂
    cases i₀ <;> exact hy_bim
  have hcomm_j : (φ₀.1 (omegaD D) * y - y * φ₀.1 (omegaD D)) * invB11 j11 ∈ O11 i₀ :=
    commutator_mul_invB11_j11_mem_O11 i₀ φ₀.2 hy_O
  obtain ⟨m, hm⟩ := nrd_O11_int i₀ hcomm_j
  have hident : star ((2 : ℚ) • h₁) * c2' * ((2 : ℚ) • h₂) =
      φ₀.1 (omegaD D) * y - y * φ₀.1 (omegaD D) := by
    have hst₁ : star h₁ = nrd h₁ • invB11 h₁ := by
      rw [invB11, smul_smul, mul_inv_cancel₀ (nrd_pos_B11 hh₁_ne).ne', one_smul]
    have h1 : star h₁ * φ₁.1 (omegaD D) = φ₀.1 (omegaD D) * star h₁ := by
      rw [hφ₁_eq, hst₁, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      congr 1
      rw [← mul_assoc, ← mul_assoc, invB11_mul hh₁_ne, one_mul]
    have h2 : φ₂.1 (omegaD D) * h₂ = h₂ * φ₀.1 (omegaD D) := by
      rw [hφ₂_eq, mul_assoc, invB11_mul hh₂_ne, mul_one]
    have hst2 : star ((2 : ℚ) • h₁) = (2 : ℚ) • star h₁ := by ext <;> simp
    dsimp only [c2', y]
    rw [mul_sub, sub_mul, hst2]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    congr 1
    · congr 2; rw [← mul_assoc (star h₁), h1, mul_assoc, mul_assoc, mul_assoc]
    · congr 2; rw [mul_assoc (star h₁), mul_assoc b, h2, ← mul_assoc, ← mul_assoc]
  have hnrd_ident : nrd ((2 : ℚ) • h₁) * nrd c2' * nrd ((2 : ℚ) • h₂) = 11 * (m : ℚ) := by
    have h1 : nrd (star ((2 : ℚ) • h₁) * c2' * ((2 : ℚ) • h₂)) =
        nrd (φ₀.1 (omegaD D) * y - y * φ₀.1 (omegaD D)) := congrArg nrd hident
    rw [nrd_mul_B11, nrd_mul_B11, show nrd (star ((2 : ℚ) • h₁)) = nrd ((2 : ℚ) • h₁) by simp [nrd]] at h1
    have h2 : nrd ((φ₀.1 (omegaD D) * y - y * φ₀.1 (omegaD D)) * invB11 j11) =
        nrd (φ₀.1 (omegaD D) * y - y * φ₀.1 (omegaD D)) / 11 := by
      rw [nrd_mul_B11, invB11_j11_eq,
        show nrd ((-1 / 11 : ℚ) • j11) = 1 / 11 by simp [nrd, j11]; norm_num]
      ring
    linarith
  rw [hk₁, hk₂, hk] at hnrd_ident
  set s : ℤ := (if j₁ = i₀ then 1 else 2) * (if j₁ = j₂ then 1 else 2) * (if j₂ = i₀ then 1 else 2)
  have hs_eq : (s : ℚ) = nrdScale11 j₁ i₀ * nrdScale11 j₁ j₂ * nrdScale11 j₂ i₀ := by
    dsimp only [s, nrdScale11]; cases j₁ <;> cases i₀ <;> cases j₂ <;> norm_num
  have hprod_z : s * k₁ * k * k₂ = 11 * m := by
    have hq : ((s * k₁ * k * k₂ : ℤ) : ℚ) = ((11 * m : ℤ) : ℚ) := by
      push_cast; rw [hs_eq]; linarith
    exact_mod_cast hq
  have h11_dvd : (11 : ℤ) ∣ s * k₁ * k * k₂ := ⟨m, hprod_z⟩
  have hp11 : Prime (11 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 11)
  have hs_not11 : ¬ (11 : ℤ) ∣ s := by
    dsimp only [s]; cases j₁ <;> cases i₀ <;> cases j₂ <;> decide
  rcases hp11.dvd_mul.mp h11_dvd with h1 | h2
  · rcases hp11.dvd_mul.mp h1 with h3 | h4
    · rcases hp11.dvd_mul.mp h3 with h5 | h6
      · exact absurd h5 hs_not11
      · exact absurd h6 hk₁_not11
    · exact h4
  · exact absurd h2 hk₂_not11

/-- `tau11 (conjX11 baseX11)` lies in the positive orbit `X11Pos`. -/
private lemma tau11_conjX11_mem_X11Pos {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    tau11 D (conjX11 D (baseX11 hD_neg hD_fund hχ11)) ∈ X11Pos hD_neg hD_fund hχ11 := by
  set x₀ := baseX11 hD_neg hD_fund hχ11
  obtain ⟨s, hs⟩ := (X11_equiv_sum_X11Pos hD_neg hD_fund hχ11).surjective (conjX11 D x₀)
  rcases s with x | x
  · exfalso
    have hconj_pos : conjX11 D x₀ ∈ X11Pos hD_neg hD_fund hχ11 := by
      have : x.1 = conjX11 D x₀ := hs
      rw [← this]; exact x.2
    have hx₀_pos : x₀ ∈ X11Pos hD_neg hD_fund hχ11 := ⟨1, clKAct11_one hD_neg hD_fund x₀⟩
    obtain ⟨p₀, hp₀⟩ := Quotient.exists_rep x₀
    rcases p₀ with ⟨i₀, φ₀⟩
    rw [← hp₀] at hx₀_pos hconj_pos
    have h1_mem : (1 : B11) ∈ bimod11 i₀ i₀ := by cases i₀; exact O1.one_mem; exact O2.one_mem
    have hanti := antiIntertwine_mul_invB11_j11_mem_bimod11 hD_neg hD_fund hχ11 hx₀_pos
      (show (⟦⟨i₀, ⟨φ₀.1.comp (conjK D), _⟩⟩⟧ : X11 D) ∈ X11Pos hD_neg hD_fund hχ11 from hconj_pos)
      h1_mem
    have hdiff : φ₀.1 (omegaD D) * 1 - 1 * (φ₀.1.comp (conjK D)) (omegaD D) = φ₀.1 ⟨0, 1⟩ := by
      rw [mul_one, one_mul, AlgHom.comp_apply, conjK_omegaD, ← map_sub]
      congr 1; ext <;> simp [omegaD] <;> ring
    rw [hdiff] at hanti
    have hδ_O : φ₀.1 ⟨0, 1⟩ * invB11 j11 ∈ O11 i₀ := by cases i₀ <;> exact hanti
    obtain ⟨m, hm⟩ := nrd_O11_int i₀ hδ_O
    have hnrd_δ : nrd (φ₀.1 ⟨0, 1⟩) = -(D : ℚ) := by
      rw [nrd_algHom_B11 hD_neg φ₀.1 ⟨0, 1⟩]; simp
    have hq : (-(D : ℚ)) / 11 = (m : ℚ) := by
      rw [← hm, nrd_mul_B11, hnrd_δ, invB11_j11_eq,
        show nrd ((-1 / 11 : ℚ) • j11) = 1 / 11 by simp [nrd, j11]; norm_num]
      ring
    have hD_dvd : (11 : ℤ) ∣ D := ⟨-m, by exact_mod_cast (by push_cast; linarith : (D : ℚ) = ((11 * (-m) : ℤ) : ℚ))⟩
    have h11_zero : (D : ZMod 11) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd D 11).mpr hD_dvd
    exact not_isSquare_zmod11_of_chiD_neg_one hD_fund hχ11 (h11_zero ▸ ⟨0, by simp⟩)
  · have hx_eq : tau11 D x.1 = conjX11 D x₀ := hs
    rw [← hx_eq, tau11_invol]
    exact x.2

/-! ### Section 4b: Norm of `idealProd11_rep` and the intertwining ideal bijection -/

private lemma idealProd11_mono {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    (L : AddSubgroup B11) {𝔞 𝔟 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} (h : 𝔞 ≤ 𝔟) :
    idealProd11 φ L 𝔞 ≤ idealProd11 φ L 𝔟 := by
  rw [idealProd11, AddSubgroup.closure_le]
  rintro _ ⟨z, hz, γ, hγ, rfl⟩
  exact AddSubgroup.subset_closure ⟨z, hz, γ, h hγ, rfl⟩

private lemma idealProd11_mul_right {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11)
    (L : AddSubgroup B11) (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))
    {x : B11} (hx : x ∈ idealProd11 φ L 𝔞) (γ : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
    x * φ γ.1 ∈ idealProd11 φ L 𝔞 := by
  induction hx using AddSubgroup.closure_induction with
  | mem _ h =>
    rcases h with ⟨z, hz, α, hα, rfl⟩
    rw [mul_assoc, ← map_mul]
    exact AddSubgroup.subset_closure ⟨z, hz, α * γ, Ideal.mul_mem_right γ 𝔞 hα, rfl⟩
  | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact AddSubgroup.add_mem _ ha hb
  | neg a _ ha => rw [neg_mul]; exact AddSubgroup.neg_mem _ ha

private lemma mem_ideal_iff_R11_mul_le_idealProd11 {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    {i : Bool} {φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11} (hφ : φ (omegaD D) ∈ O11 i)
    {𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} (h𝔞 : 𝔞 ≠ ⊥)
    (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
    (∀ z ∈ R11 i, z * φ α.1 ∈ idealProd11 φ (R11 i) 𝔞) ↔ α ∈ 𝔞 := by
  constructor
  · intro hle
    by_contra hnot
    let 𝔟 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) := 𝔞 ⊔ Ideal.span {α}
    have h𝔞_le_𝔟 : 𝔞 ≤ 𝔟 := le_sup_left
    have h𝔟_ne : 𝔟 ≠ ⊥ := fun h0 ↦ h𝔞 (le_bot_iff.mp (h0 ▸ h𝔞_le_𝔟))
    have hL_eq : idealProd11 φ (R11 i) 𝔟 = idealProd11 φ (R11 i) 𝔞 := by
      refine le_antisymm ?_ (idealProd11_mono φ (R11 i) h𝔞_le_𝔟)
      rw [idealProd11, AddSubgroup.closure_le]
      rintro _ ⟨z, hz, γ, hγ, rfl⟩
      rw [Submodule.mem_sup] at hγ
      rcases hγ with ⟨a, ha, b, hb, rfl⟩
      rw [Ideal.mem_span_singleton] at hb
      rcases hb with ⟨c, rfl⟩
      have h1 : z * φ (a.1 + α.1 * c.1) = z * φ a.1 + (z * φ α.1) * φ c.1 := by
        rw [map_add, map_mul, mul_add, mul_assoc]
      change z * φ (a.1 + α.1 * c.1) ∈ idealProd11 φ (R11 i) 𝔞
      rw [h1]
      refine AddSubgroup.add_mem _ (AddSubgroup.subset_closure ⟨z, hz, a, ha, rfl⟩) ?_
      have hzα : z * φ α.1 ∈ idealProd11 φ (R11 i) 𝔞 := hle z hz
      exact idealProd11_mul_right φ (R11 i) 𝔞 hzα c
    -- Pick a nonzero ideal `𝔠` such that `𝔟 * 𝔠 = Ideal.span {β}` is principal.
    let 𝔟0 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :=
      ⟨𝔟, mem_nonZeroDivisors_iff_ne_zero.mpr h𝔟_ne⟩
    obtain ⟨𝔠0, h𝔠0⟩ := ClassGroup.mk0_surjective (ClassGroup.mk0 𝔟0)⁻¹
    have hprinc : Submodule.IsPrincipal (𝔟 * 𝔠0.1) := by
      have h1 : ClassGroup.mk0 (𝔟0 * 𝔠0) = 1 := by rw [map_mul, h𝔠0, mul_inv_cancel]
      rwa [ClassGroup.mk0_eq_one_iff] at h1
    obtain ⟨β, hβ⟩ := hprinc
    have h𝔟𝔠_eq : 𝔟 * 𝔠0.1 = Ideal.span {β} := by simpa only [Ideal.submodule_span_eq] using hβ
    have h𝔠_ne : 𝔠0.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔠0.2
    have hβ_ne : β ≠ 0 := by
      intro h0; rw [h0, Ideal.span_singleton_zero] at h𝔟𝔠_eq
      exact mul_ne_zero h𝔟_ne h𝔠_ne h𝔟𝔠_eq
    have hle_β : 𝔞 * 𝔠0.1 ≤ Ideal.span {β} := by
      rw [← h𝔟𝔠_eq]; exact Ideal.mul_mono_left h𝔞_le_𝔟
    obtain ⟨𝔡, h𝔡_eq⟩ := Ideal.dvd_iff_le.mpr hle_β
    have hL_𝔡 : idealProd11 φ (R11 i) 𝔡 = R11 i := by
      have h1 : idealProd11 φ (R11 i) (𝔞 * 𝔠0.1) = idealProd11 φ (R11 i) (𝔟 * 𝔠0.1) := by
        rw [← idealProd11_mul_ideal, ← idealProd11_mul_ideal, hL_eq]
      rw [h𝔡_eq, h𝔟𝔠_eq, mul_comm (Ideal.span {β}) 𝔡, ← idealProd11_mul_ideal,
        idealProd11_span_singleton φ (R11 i)
          (fun γ z hz ↦ (mul_mem_R11_iff i _).mpr (algHom_mem_O11 hD_neg hD_fund i φ hφ γ) z hz) β,
        idealProd11_span_singleton φ (idealProd11 φ (R11 i) 𝔡)
          (fun γ z hz ↦ idealProd11_mul_right φ (R11 i) 𝔡 hz γ) β] at h1
      have hφβ_ne : φ β.1 ≠ 0 := fun h0 ↦
        hβ_ne (Subtype.ext (RingHom.injective φ.toRingHom (h0.trans (map_zero φ).symm)))
      ext z
      have hiff := congrArg (fun S : AddSubgroup B11 ↦ z * φ β.1 ∈ S) h1
      simp only [AddSubgroup.mem_map, AddMonoidHom.coe_mulRight] at hiff
      constructor
      · intro hz
        obtain ⟨w, hw, hw_eq⟩ := hiff.mp ⟨z, hz, rfl⟩
        change w * φ β.1 = z * φ β.1 at hw_eq
        have hzw : w = z := by
          have := congrArg (· * invB11 (φ β.1)) hw_eq
          rwa [mul_assoc, mul_assoc, mul_invB11 hφβ_ne, mul_one, mul_one] at this
        rwa [← hzw]
      · intro hz
        obtain ⟨w, hw, hw_eq⟩ := hiff.mpr ⟨z, hz, rfl⟩
        change w * φ β.1 = z * φ β.1 at hw_eq
        have hzw : w = z := by
          have := congrArg (· * invB11 (φ β.1)) hw_eq
          rwa [mul_assoc, mul_assoc, mul_invB11 hφβ_ne, mul_one, mul_one] at this
        rwa [← hzw]
    have h𝔡_ne : 𝔡 ≠ ⊥ := fun h0 ↦
      (Ideal.mul_eq_bot.mp (by rw [h𝔡_eq, h0, Ideal.mul_bot])).elim h𝔞 h𝔠_ne
    have h𝔡_top : 𝔡 = ⊤ := idealProd11_eq_self_iff_top hD_neg hD_fund i φ hφ 𝔡 h𝔡_ne hL_𝔡
    rw [h𝔡_top, Ideal.mul_top, ← h𝔟𝔠_eq] at h𝔡_eq
    have h𝔞_eq_𝔟 : 𝔞 = 𝔟 := mul_right_cancel₀ h𝔠_ne h𝔡_eq
    exact hnot (h𝔞_eq_𝔟 ▸ Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton α)))
  · intro hα z hz
    exact AddSubgroup.subset_closure ⟨z, hz, α, hα, rfl⟩

private lemma nrd_idealProd11_rep_nat {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    {i j : Bool} {φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11} (hφ : φ (omegaD D) ∈ O11 i)
    {𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}
    {g : B11} (hg : g ≠ 0)
    (hL_eq : idealProd11 φ (R11 i) 𝔞 = (R11 j).map (AddMonoidHom.mulRight g)) :
    ∃ r : ℕ, 0 < r ∧
      nrd g * (if j then (2 : ℚ) else 1) = (r : ℚ) * (if i then (2 : ℚ) else 1) ∧
      (r = 1 ↔ 𝔞 = ⊤) := by
  have hL_le : (R11 j).map (AddMonoidHom.mulRight g) ≤ R11 i := by
    rw [← hL_eq]
    exact idealProd11_le φ
      (fun γ z hz ↦ (mul_mem_R11_iff i _).mpr (algHom_mem_O11 hD_neg hD_fund i φ hφ γ) z hz) 𝔞
  have hng_pos : 0 < nrd g := nrd_pos_B11 hg
  have htop_iff : (∀ z, z ∈ (R11 j).map (AddMonoidHom.mulRight g) ↔ z ∈ R11 i) ↔ 𝔞 = ⊤ := by
    constructor
    · intro hiff
      by_cases h𝔞0 : 𝔞 = ⊥
      · exfalso
        have h1 : (R11 j).map (AddMonoidHom.mulRight g) = ⊥ := by
          rw [← hL_eq, h𝔞0, idealProd11]
          rw [eq_bot_iff, AddSubgroup.closure_le]
          rintro _ ⟨z, _, γ, hγ, rfl⟩
          rw [Ideal.mem_bot] at hγ
          simp [hγ]
        have h1_mem : (1 : B11) ∈ O1 := O1.one_mem
        have hmem_bot : (if i then (⟨2, 0, 0, 0⟩ : B11) else 1) ∈ (⊥ : AddSubgroup B11) := by
          rw [← h1, hiff]
          cases i
          · exact O1.one_mem
          · exact ⟨![1, 0, 0, 0], by ext <;> simp [ofCoord_I12_11]⟩
        rw [AddSubgroup.mem_bot] at hmem_bot
        cases i <;> simp at hmem_bot
        have := congrArg QuaternionAlgebra.re hmem_bot; norm_num at this
      · exact idealProd11_eq_self_iff_top hD_neg hD_fund i φ hφ 𝔞 h𝔞0 (hL_eq.trans (AddSubgroup.ext hiff))
    · intro htop z
      rw [← hL_eq, htop]
      have htop_eq : idealProd11 φ (R11 i) ⊤ = R11 i := by
        refine le_antisymm (idealProd11_le φ
          (fun γ z hz ↦ (mul_mem_R11_iff i _).mpr (algHom_mem_O11 hD_neg hD_fund i φ hφ γ) z hz) ⊤) ?_
        intro w hw
        exact AddSubgroup.subset_closure ⟨w, hw, 1, Submodule.mem_top, by simp⟩
      rw [htop_eq]
  cases i <;> cases j
  · have hgO1 : g ∈ O1 := hL_le ⟨1, O1.one_mem, one_mul g⟩
    obtain ⟨k, hk⟩ := nrd_O11_int false hgO1
    have hk_pos : 0 < k := by exact_mod_cast hk ▸ hng_pos
    refine ⟨k.toNat, by omega, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      rw [hk]; exact_mod_cast (Int.toNat_of_nonneg hk_pos.le).symm
    · rw [← htop_iff]
      constructor
      · intro h1
        have hk1 : k = 1 := by omega
        have hng1 : nrd g = 1 := by rw [hk, hk1, Int.cast_one]
        have hst : star g * g = 1 := by
          have := mul_star_eq_nrd (star g)
          rw [star_star, show nrd (star g) = nrd g by simp [nrd], hng1] at this
          simpa using this
        have hgst : g * star g = 1 := by
          have := mul_star_eq_nrd g; rw [hng1] at this; simpa using this
        intro z
        refine ⟨fun hz ↦ hL_le hz, fun hz ↦ ⟨z * star g, O1.mul_mem hz (star_mem_O11 false hgO1), ?_⟩⟩
        change z * star g * g = z; rw [mul_assoc, hst, mul_one]
      · intro hiff
        have h1mem : (1 : B11) ∈ (R11 false).map (AddMonoidHom.mulRight g) :=
          (hiff 1).mpr O1.one_mem
        rcases h1mem with ⟨a, ha, ha_eq⟩
        change a * g = 1 at ha_eq
        obtain ⟨ka, hka⟩ := nrd_O11_int false ha
        have hprod : nrd a * nrd g = 1 := by rw [← nrd_mul_B11, ha_eq]; simp [nrd]
        have hka_pos : 0 < ka := by
          have ha_ne : a ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at ha_eq; exact zero_ne_one ha_eq
          exact_mod_cast hka ▸ nrd_pos_B11 ha_ne
        have hkak : ka * k = 1 := by
          exact_mod_cast (by push_cast; rw [← hka, ← hk]; exact hprod : ((ka * k : ℤ) : ℚ) = 1)
        have hk1 : k = 1 := by nlinarith
        omega
  · have h2g : (2 : ℚ) • g ∈ bimod11 true false := two_smul_mem_bimod11_of_R11_mul_le false true hL_le
    obtain ⟨k, hk⟩ := nrd_bimod11_int true false h2g
    simp only [nrdScale11, Bool.true_eq_false, ↓reduceIte] at hk
    have h4g : nrd ((2 : ℚ) • g) = 4 * nrd g := by simp [nrd]; ring
    have h2ng : 2 * nrd g = (k : ℚ) := by linarith
    have hk_pos : 0 < k := by exact_mod_cast h2ng ▸ mul_pos (by norm_num : (0 : ℚ) < 2) hng_pos
    refine ⟨k.toNat, by omega, ?_, ?_⟩
    · simp only [↓reduceIte, Bool.false_eq_true, mul_one]
      rw [mul_comm, h2ng]; exact_mod_cast (Int.toNat_of_nonneg hk_pos.le).symm
    · rw [← htop_iff]
      constructor
      · intro h1
        exfalso
        have hk1 : k = 1 := by omega
        rcases h2g with ⟨x, hx, hx_eq⟩
        have hnx : nrd x = 2 := by
          have : nrd (star x) = nrd x := by simp [nrd]
          rw [← this, show star x = (2 : ℚ) • g from hx_eq, hk, hk1]; norm_num
        exact nrd_I12_11_ne_two hx hnx
      · intro hiff
        exfalso
        have h1 : (R11 true).map (AddMonoidHom.mulRight g) = R11 false := AddSubgroup.ext hiff
        have h1' : (R11 false).map (AddMonoidHom.mulRight (1 : B11)) = (R11 true).map (AddMonoidHom.mulRight g) := by
          rw [h1]; ext z; simp
        obtain ⟨hft, _, _⟩ := R11_map_mulRight_eq_iff (i₁ := false) (i₂ := true) one_ne_zero hg h1'
        exact Bool.false_ne_true hft
  · have hgI12 : g ∈ I12_11 := hL_le ⟨1, O1.one_mem, one_mul g⟩
    obtain ⟨k, hk⟩ := nrd_bimod11_int false true hgI12
    simp only [nrdScale11, Bool.false_eq_true, ↓reduceIte] at hk
    have hk_pos : 0 < k := by exact_mod_cast (by linarith : (0 : ℚ) < (k : ℚ))
    refine ⟨k.toNat, by omega, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      rw [hk, mul_comm]; congr 1; exact_mod_cast (Int.toNat_of_nonneg hk_pos.le).symm
    · rw [← htop_iff]
      constructor
      · intro h1
        exfalso
        have hk1 : k = 1 := by omega
        exact nrd_I12_11_ne_two hgI12 (by rw [hk, hk1]; norm_num)
      · intro hiff
        exfalso
        have h1 : (R11 false).map (AddMonoidHom.mulRight g) = R11 true := AddSubgroup.ext hiff
        have h1' : (R11 true).map (AddMonoidHom.mulRight (1 : B11)) = (R11 false).map (AddMonoidHom.mulRight g) := by
          rw [h1]; ext z; simp
        obtain ⟨htf, _, _⟩ := R11_map_mulRight_eq_iff (i₁ := true) (i₂ := false) one_ne_zero hg h1'
        exact Bool.false_ne_true htf.symm
  · have hgO2 : g ∈ O2 := (mul_mem_I12_11_iff_mem_O2 g).mp fun a ha ↦ hL_le ⟨a, ha, rfl⟩
    obtain ⟨k, hk⟩ := nrd_O11_int true hgO2
    have hk_pos : 0 < k := by exact_mod_cast hk ▸ hng_pos
    refine ⟨k.toNat, by omega, ?_, ?_⟩
    · simp only [↓reduceIte]
      rw [hk]; congr 1; exact_mod_cast (Int.toNat_of_nonneg hk_pos.le).symm
    · rw [← htop_iff]
      constructor
      · intro h1
        have hk1 : k = 1 := by omega
        have hng1 : nrd g = 1 := by rw [hk, hk1, Int.cast_one]
        have hst : star g * g = 1 := by
          have := mul_star_eq_nrd (star g)
          rw [star_star, show nrd (star g) = nrd g by simp [nrd], hng1] at this
          simpa using this
        intro z
        refine ⟨fun hz ↦ hL_le hz, fun hz ↦ ⟨z * star g, I12_11_mul_O2 hz (star_mem_O11 true hgO2), ?_⟩⟩
        change z * star g * g = z; rw [mul_assoc, hst, mul_one]
      · intro hiff
        have h1 : (R11 true).map (AddMonoidHom.mulRight (1 : B11)) = (R11 true).map (AddMonoidHom.mulRight g) := by
          rw [AddSubgroup.ext hiff]; ext z; simp
        obtain ⟨_, u, hu⟩ := R11_map_mulRight_eq_iff (i₁ := true) (i₂ := true) one_ne_zero hg h1
        have hng1 : nrd g = 1 := by
          have h1' : nrd (1 : B11) = nrd (u.1 : B11) * nrd g := by rw [← nrd_mul_B11, ← hu]
          rw [nrd_unit_O11 true u, one_mul, show nrd (1 : B11) = 1 by simp [nrd]] at h1'
          exact h1'.symm
        have hk1 : k = 1 := by exact_mod_cast (hk.symm.trans hng1)
        omega

/-- For any nonzero ideal `𝔞` of `𝓞 K` and `idealProd11 φ (R11 i) 𝔞 = (R11 j).map (mulRight g)`,
`nrd g * (if j then 2 else 1) = Ideal.absNorm 𝔞 * (if i then 2 else 1)`. -/
private lemma nrd_idealProd11_rep {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥) :
    ∀ {i j : Bool} {φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11} (_hφ : φ (omegaD D) ∈ O11 i)
      {g : B11} (_hg : g ≠ 0)
      (_hL_eq : idealProd11 φ (R11 i) 𝔞 = (R11 j).map (AddMonoidHom.mulRight g)),
      nrd g * (if j then (2 : ℚ) else 1) =
        (Ideal.absNorm 𝔞 : ℚ) * (if i then (2 : ℚ) else 1) := by
  -- Strong induction on `Ideal.absNorm 𝔞`.
  suffices h : ∀ n : ℕ, ∀ (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))),
      𝔞 ≠ ⊥ → Ideal.absNorm 𝔞 = n →
      ∀ {i j : Bool} {φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11} (_hφ : φ (omegaD D) ∈ O11 i)
        {g : B11} (_hg : g ≠ 0)
        (_hL_eq : idealProd11 φ (R11 i) 𝔞 = (R11 j).map (AddMonoidHom.mulRight g)),
        nrd g * (if j then (2 : ℚ) else 1) =
          (Ideal.absNorm 𝔞 : ℚ) * (if i then (2 : ℚ) else 1) by
    intro i j φ hφ g hg hL_eq
    exact h (Ideal.absNorm 𝔞) 𝔞 h𝔞 rfl hφ hg hL_eq
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝔞 h𝔞 hn i j φ hφ g hg hL_eq
    by_cases htop : 𝔞 = ⊤
    · subst htop
      obtain ⟨r, _, hr_eq, hr_top⟩ := nrd_idealProd11_rep_nat hD_neg hD_fund hφ hg hL_eq
      rw [hr_top.mpr rfl] at hr_eq
      rw [Ideal.absNorm_top]
      simpa using hr_eq
    · -- Pick a maximal (hence prime) ideal `𝔭 ≥ 𝔞`, write `𝔞 = 𝔭 * 𝔟`.
      obtain ⟨𝔭, h𝔭_max, h𝔞_le_𝔭⟩ := Ideal.exists_le_maximal 𝔞 htop
      have h𝔭_prime : 𝔭.IsPrime := h𝔭_max.isPrime
      have h𝔭_ne_bot : 𝔭 ≠ ⊥ := fun h0 ↦ h𝔞 (le_bot_iff.mp (h0 ▸ h𝔞_le_𝔭))
      have h𝔭_ne_top : 𝔭 ≠ ⊤ := h𝔭_max.ne_top
      obtain ⟨𝔟, h𝔞_eq⟩ := Ideal.dvd_iff_le.mpr h𝔞_le_𝔭
      have h𝔟_ne : 𝔟 ≠ ⊥ := fun h0 ↦ h𝔞 (by rw [h𝔞_eq, h0, Ideal.mul_bot])
      -- First prove the formula for `𝔭`!
      have h𝔭_formula : ∀ {i' j' : Bool} {φ' : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11}
          (_hφ' : φ' (omegaD D) ∈ O11 i') {g' : B11} (_hg' : g' ≠ 0)
          (_hL' : idealProd11 φ' (R11 i') 𝔭 = (R11 j').map (AddMonoidHom.mulRight g')),
          nrd g' * (if j' then (2 : ℚ) else 1) =
            (Ideal.absNorm 𝔭 : ℚ) * (if i' then (2 : ℚ) else 1) := by
        intro i' j' φ' hφ' g' hg' hL'
        -- Find the rational prime `q` lying below `𝔭`.
        have hpos_p : 0 < Ideal.absNorm 𝔭 :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔭_ne_bot)
        have hgt1_p : 1 < Ideal.absNorm 𝔭 := by
          by_contra hle1
          have heq1 : Ideal.absNorm 𝔭 = 1 := by omega
          exact h𝔭_ne_top (Ideal.absNorm_eq_one_iff.mp heq1)
        obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Ideal.absNorm 𝔭 ≠ 1)
        have hq_mem : ((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
          have hN_mem : ((Ideal.absNorm 𝔭 : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 :=
            Ideal.absNorm_mem 𝔭
          have hchar : ∀ (a b : ℕ), ((a * b : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 →
              ((a : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 ∨
              ((b : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := fun a b hab ↦ by
            rw [Nat.cast_mul] at hab; exact h𝔭_prime.mem_or_mem hab
          -- Since `𝔭` is prime, every prime divisor of `Ideal.absNorm 𝔭` is unique, hence `q ∈ 𝔭`.
          have hmem_of_pow : ∀ m : ℕ, 0 < m → ((m : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 →
              ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ ((p : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
            intro m
            induction m using Nat.strong_induction_on with
            | ind m ihm =>
              intro hm hmem
              by_cases hm1 : m = 1
              · subst hm1; exfalso; rw [Nat.cast_one] at hmem
                exact h𝔭_ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 hmem isUnit_one)
              · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
                obtain ⟨k, rfl⟩ := hpm
                rcases hchar p k hmem with hp_mem | hk_mem
                · exact ⟨p, hp, dvd_mul_right p k, hp_mem⟩
                · have hk_pos : 0 < k := Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hm)
                  have hk_lt : k < p * k := lt_mul_of_one_lt_left hk_pos hp.one_lt
                  obtain ⟨p', hp', hp'k, hp'mem⟩ := ihm k hk_lt hk_pos hk_mem
                  exact ⟨p', hp', dvd_mul_of_dvd_right hp'k p, hp'mem⟩
          obtain ⟨p₀, hp₀, _, hp₀_mem⟩ := hmem_of_pow (Ideal.absNorm 𝔭) hpos_p hN_mem
          have h𝔭_le_p₀ : Ideal.span {((p₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} ≤ 𝔭 :=
            Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp₀_mem)
          have hdvd_norm : Ideal.absNorm 𝔭 ∣ Ideal.absNorm (Ideal.span {((p₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) :=
            Ideal.absNorm_dvd_absNorm_of_le h𝔭_le_p₀
          have hnorm_p₀ : Ideal.absNorm (Ideal.span {((p₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) = p₀ ^ 2 := by
            rw [Ideal.absNorm_span_singleton]
            have h1 : Algebra.norm ℤ ((p₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) = (p₀ : ℤ) ^ 2 := by
              have hfin : Module.finrank ℤ (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) = 2 := by
                have := NumberField.RingOfIntegers.rank (QuadraticAlgebra ℚ (D : ℚ) 0)
                have h2 : Module.finrank ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) = 2 :=
                  QuadraticAlgebra.finrank_eq_two (D : ℚ) 0
                omega
              rw [show ((p₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) = algebraMap ℤ _ (p₀ : ℤ) by simp,
                Algebra.norm_algebraMap, hfin]
            rw [h1, Int.natAbs_pow, Int.natAbs_natCast]
          rw [hnorm_p₀] at hdvd_norm
          have hq_dvd_p₀ : q ∣ p₀ ^ 2 := dvd_trans hq_dvd hdvd_norm
          have hq_eq : q = p₀ := (Nat.prime_dvd_prime_iff_eq hq_prime hp₀).mp (hq_prime.dvd_of_dvd_pow hq_dvd_p₀)
          rw [hq_eq]; exact_mod_cast hp₀_mem
        have hq_le : Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} ≤ 𝔭 :=
          Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_mem)
        have hnorm_q : Ideal.absNorm (Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) = q ^ 2 := by
          rw [Ideal.absNorm_span_singleton]
          have h1 : Algebra.norm ℤ ((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) = (q : ℤ) ^ 2 := by
            have hfin : Module.finrank ℤ (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) = 2 := by
              have := NumberField.RingOfIntegers.rank (QuadraticAlgebra ℚ (D : ℚ) 0)
              have h2 : Module.finrank ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) = 2 :=
                QuadraticAlgebra.finrank_eq_two (D : ℚ) 0
              omega
            rw [show ((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) = algebraMap ℤ _ (q : ℤ) by simp,
              Algebra.norm_algebraMap, hfin]
          rw [h1, Int.natAbs_pow, Int.natAbs_natCast]
        obtain ⟨𝔮, hq_eq⟩ := Ideal.dvd_iff_le.mpr hq_le
        obtain ⟨r₁, hr₁_pos, hr₁_eq, hr₁_top⟩ := nrd_idealProd11_rep_nat hD_neg hD_fund hφ' hg' hL'
        have hr₁_gt1 : 1 < r₁ := by
          have : r₁ ≠ 1 := fun h1 ↦ h𝔭_ne_top (hr₁_top.mp h1)
          omega
        by_cases h𝔮_top : 𝔮 = ⊤
        · rw [h𝔮_top, Ideal.mul_top] at hq_eq
          have hL_q : idealProd11 φ' (R11 i') 𝔭 = (R11 i').map (AddMonoidHom.mulRight ((q : ℚ) : B11)) := by
            rw [← hq_eq]
            have hsp := idealProd11_span_singleton φ' (R11 i')
              (fun γ z hz ↦ (mul_mem_R11_iff i' _).mpr (algHom_mem_O11 hD_neg hD_fund i' φ' hφ' γ) z hz)
              ((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))
            have hφq : φ' (((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : QuadraticAlgebra ℚ (D : ℚ) 0) = ((q : ℚ) : B11) := by
              change φ' ((q : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) = ((q : ℚ) : B11)
              rw [map_intCast]; ext <;> simp
            rwa [hφq] at hsp
          have hq_ne_B : ((q : ℚ) : B11) ≠ 0 := by
            intro h0; have := congrArg QuaternionAlgebra.re h0
            simp at this; exact hq_prime.ne_zero this
          obtain ⟨hij', u, hu⟩ := R11_map_mulRight_eq_iff hq_ne_B hg' (hL_q.symm.trans hL')
          subst hij'
          have hng' : nrd g' = (q : ℚ) ^ 2 := by
            have h1 : nrd ((q : ℚ) : B11) = nrd (u.1 : B11) * nrd g' := by
              rw [← nrd_mul_B11, ← hu]
            rw [nrd_unit_O11 i' u, one_mul, show nrd ((q : ℚ) : B11) = (q : ℚ) ^ 2 by simp [nrd]] at h1
            exact h1.symm
          rw [hng', ← hq_eq, hnorm_q]; push_cast; ring
        · have h𝔮_ne : 𝔮 ≠ ⊥ := by
            intro h0; rw [h0, Ideal.mul_bot] at hq_eq
            have : Ideal.absNorm (Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) = 0 := by
              rw [hq_eq, Ideal.absNorm_bot]
            rw [hnorm_q] at this; exact pow_ne_zero 2 hq_prime.ne_zero this
          set φ'' := (conjB11 hg').toAlgHom.comp φ'
          have hφ'' : φ'' (omegaD D) ∈ O11 j' := by
            rw [← mul_mem_R11_iff j']
            intro a ha
            have ha' : a * g' ∈ idealProd11 φ' (R11 i') 𝔭 := hL' ▸ ⟨a, ha, rfl⟩
            have hmul : (a * g') * φ' (omegaD D) ∈ idealProd11 φ' (R11 i') 𝔭 :=
              idealProd11_mul_right φ' (R11 i') 𝔭 ha' ⟨omegaD D, omegaD_isIntegral hD_fund⟩
            rw [hL'] at hmul
            rcases hmul with ⟨b, hb, hb_eq⟩
            have hbeq : a * φ'' (omegaD D) = b := by
              change a * (g' * φ' (omegaD D) * invB11 g') = b
              have hb_eq' : b * g' = a * g' * φ' (omegaD D) := hb_eq
              have := congrArg (· * invB11 g') hb_eq'
              rw [mul_assoc b, mul_invB11 hg', mul_one] at this
              rw [this]; simp only [mul_assoc]
            rwa [hbeq]
          obtain ⟨k', g'', hg'', hL'', _⟩ := idealProd11_rep hD_neg hD_fund j' φ'' hφ'' 𝔮 h𝔮_ne
          obtain ⟨r₂, hr₂_pos, hr₂_eq, hr₂_top⟩ := nrd_idealProd11_rep_nat hD_neg hD_fund hφ'' hg'' hL''
          have hr₂_gt1 : 1 < r₂ := by
            have : r₂ ≠ 1 := fun h1 ↦ h𝔮_top (hr₂_top.mp h1)
            omega
          -- Combine `hL'` and `hL''` to get `idealProd11 φ' (R11 i') (𝔭 * 𝔮) = (R11 k').map (mulRight (g'' * g'))`.
          have hL_prod : idealProd11 φ' (R11 i') (𝔭 * 𝔮) = (R11 k').map (AddMonoidHom.mulRight (g'' * g')) := by
            rw [← idealProd11_mul_ideal, hL']
            have hmap : idealProd11 φ' ((R11 j').map (AddMonoidHom.mulRight g')) 𝔮 =
                (idealProd11 φ'' (R11 j') 𝔮).map (AddMonoidHom.mulRight g') := by
              rw [show φ'' = (conjB11 hg').toAlgHom.comp φ' from rfl, idealProd11_conjB11, AddSubgroup.map_map]
              ext z; simp only [AddSubgroup.mem_map, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulRight]
              constructor
              · intro hz; exact ⟨z, hz, by rw [mul_assoc, invB11_mul hg', mul_one]⟩
              · rintro ⟨w, hw, rfl⟩; rwa [mul_assoc, invB11_mul hg', mul_one]
            rw [hmap, hL'', AddSubgroup.map_map]
            congr 1; ext1 z; exact mul_assoc z g'' g'
          have hL_q : idealProd11 φ' (R11 i') (𝔭 * 𝔮) = (R11 i').map (AddMonoidHom.mulRight ((q : ℚ) : B11)) := by
            rw [← hq_eq]
            have hsp := idealProd11_span_singleton φ' (R11 i')
              (fun γ z hz ↦ (mul_mem_R11_iff i' _).mpr (algHom_mem_O11 hD_neg hD_fund i' φ' hφ' γ) z hz)
              ((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))
            have hφq : φ' (((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : QuadraticAlgebra ℚ (D : ℚ) 0) = ((q : ℚ) : B11) := by
              change φ' ((q : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0) = ((q : ℚ) : B11)
              rw [map_intCast]; ext <;> simp
            rwa [hφq] at hsp
          have hq_ne_B : ((q : ℚ) : B11) ≠ 0 := by
            intro h0; have := congrArg QuaternionAlgebra.re h0
            simp at this; exact hq_prime.ne_zero this
          have hgg_ne : g'' * g' ≠ 0 := fun h0 ↦ hg'' (by
            have := congrArg (· * invB11 g') h0
            rwa [mul_assoc, mul_invB11 hg', mul_one, zero_mul] at this)
          obtain ⟨hik', u, hu⟩ := R11_map_mulRight_eq_iff hq_ne_B hgg_ne (hL_q.symm.trans hL_prod)
          subst hik'
          have hnrd_prod : nrd g'' * nrd g' = (q : ℚ) ^ 2 := by
            have h1 : nrd ((q : ℚ) : B11) = nrd (u.1 : B11) * (nrd g'' * nrd g') := by
              rw [← nrd_mul_B11, ← nrd_mul_B11, ← hu]
            rw [nrd_unit_O11 i' u, one_mul, show nrd ((q : ℚ) : B11) = (q : ℚ) ^ 2 by simp [nrd]] at h1
            exact h1.symm
          have hr12_q : ((r₁ * r₂ : ℕ) : ℚ) = ((q ^ 2 : ℕ) : ℚ) := by
            have hsi : (if i' then (2 : ℚ) else 1) ≠ 0 := by cases i' <;> norm_num
            have hsj : (if j' then (2 : ℚ) else 1) ≠ 0 := by cases j' <;> norm_num
            have hmul : (nrd g' * (if j' then (2 : ℚ) else 1)) * (nrd g'' * (if i' then (2 : ℚ) else 1)) =
                ((r₁ : ℚ) * (if i' then (2 : ℚ) else 1)) * ((r₂ : ℚ) * (if j' then (2 : ℚ) else 1)) := by
              rw [hr₁_eq, hr₂_eq]
            have hmul2 : (nrd g'' * nrd g') * ((if i' then (2 : ℚ) else 1) * (if j' then (2 : ℚ) else 1)) =
                ((r₁ : ℚ) * (r₂ : ℚ)) * ((if i' then (2 : ℚ) else 1) * (if j' then (2 : ℚ) else 1)) := by
              linarith
            have hcancel := mul_right_cancel₀ (mul_ne_zero hsi hsj) hmul2
            push_cast; linarith
          have hr12 : r₁ * r₂ = q ^ 2 := by exact_mod_cast hr12_q
          have hr₁_eq_q : r₁ = q := by
            have hdvd1 : r₁ ∣ q ^ 2 := ⟨r₂, hr12.symm⟩
            rcases (Nat.dvd_prime_pow hq_prime).mp hdvd1 with ⟨e, he_le, rfl⟩
            have he1 : e = 1 := by
              by_contra hne
              interval_cases e
              · simp at hr₁_gt1
              · exact hne rfl
              · rw [pow_two] at hr12
                have : r₂ = 1 := by nlinarith [hq_prime.pos]
                omega
            simp [he1]
          have hnorm_p_eq_q : Ideal.absNorm 𝔭 = q := by
            have hmul_norm : Ideal.absNorm 𝔭 * Ideal.absNorm 𝔮 = q ^ 2 := by
              rw [← map_mul, ← hq_eq, hnorm_q]
            have h𝔮_gt1 : 1 < Ideal.absNorm 𝔮 := by
              have hpos_q : 0 < Ideal.absNorm 𝔮 :=
                Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔮_ne)
              have hne1 : Ideal.absNorm 𝔮 ≠ 1 := fun h1 ↦ h𝔮_top (Ideal.absNorm_eq_one_iff.mp h1)
              omega
            rcases (Nat.dvd_prime_pow hq_prime).mp ⟨Ideal.absNorm 𝔮, hmul_norm.symm⟩ with ⟨e, he_le, heq⟩
            rw [heq] at hmul_norm hgt1_p ⊢
            have he1 : e = 1 := by
              by_contra hne
              interval_cases e
              · simp at hgt1_p
              · exact hne rfl
              · rw [pow_two] at hmul_norm
                have : Ideal.absNorm 𝔮 = 1 := by nlinarith [hq_prime.pos]
                omega
            simp [he1]
          rw [hr₁_eq, hr₁_eq_q, hnorm_p_eq_q]
      -- Now apply `h𝔭_formula` and `ih` to `𝔞 = 𝔭 * 𝔟`!
      obtain ⟨j₁, g₁, hg₁, hL₁, hφ₁⟩ := idealProd11_rep hD_neg hD_fund i φ hφ 𝔭 h𝔭_ne_bot
      obtain ⟨j₂, g₂, hg₂, hL₂, _⟩ := idealProd11_rep hD_neg hD_fund j₁ ((conjB11 hg₁).toAlgHom.comp φ) hφ₁ 𝔟 h𝔟_ne
      have hL_prod : idealProd11 φ (R11 i) 𝔞 = (R11 j₂).map (AddMonoidHom.mulRight (g₂ * g₁)) := by
        rw [h𝔞_eq, ← idealProd11_mul_ideal, hL₁]
        have hmap : idealProd11 φ ((R11 j₁).map (AddMonoidHom.mulRight g₁)) 𝔟 =
            (idealProd11 ((conjB11 hg₁).toAlgHom.comp φ) (R11 j₁) 𝔟).map (AddMonoidHom.mulRight g₁) := by
          rw [idealProd11_conjB11, AddSubgroup.map_map]
          ext z; simp only [AddSubgroup.mem_map, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulRight]
          constructor
          · intro hz; exact ⟨z, hz, by rw [mul_assoc, invB11_mul hg₁, mul_one]⟩
          · rintro ⟨w, hw, rfl⟩; rwa [mul_assoc, invB11_mul hg₁, mul_one]
        rw [hmap, hL₂, AddSubgroup.map_map]
        congr 1; ext1 z; exact mul_assoc z g₂ g₁
      have hgg_ne : g₂ * g₁ ≠ 0 := fun h0 ↦ hg₂ (by
        have := congrArg (· * invB11 g₁) h0
        rwa [mul_assoc, mul_invB11 hg₁, mul_one, zero_mul] at this)
      obtain ⟨hjj₂, u, hu⟩ := R11_map_mulRight_eq_iff hg hgg_ne (hL_eq.symm.trans hL_prod)
      subst hjj₂
      have hng_eq : nrd g = nrd g₂ * nrd g₁ := by
        rw [hu, nrd_mul_B11, nrd_unit_O11 j u, one_mul, nrd_mul_B11]
      have h1 := h𝔭_formula hφ hg₁ hL₁
      have h𝔟_lt : Ideal.absNorm 𝔟 < n := by
        rw [← hn, h𝔞_eq, map_mul]
        have hpos_b : 0 < Ideal.absNorm 𝔟 := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔟_ne)
        have hpos_p : 0 < Ideal.absNorm 𝔭 := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔭_ne_bot)
        have hne1 : Ideal.absNorm 𝔭 ≠ 1 := fun h1 ↦ h𝔭_ne_top (Ideal.absNorm_eq_one_iff.mp h1)
        exact lt_mul_of_one_lt_left hpos_b (by omega)
      have h2 := ih (Ideal.absNorm 𝔟) h𝔟_lt 𝔟 h𝔟_ne rfl hφ₁ hg₂ hL₂
      rw [hng_eq, h𝔞_eq, map_mul, Nat.cast_mul]
      have hsj₁ : (if j₁ then (2 : ℚ) else 1) ≠ 0 := by cases j₁ <;> norm_num
      apply mul_right_cancel₀ hsj₁
      calc (nrd g₂ * nrd g₁) * (if j then (2 : ℚ) else 1) * (if j₁ then (2 : ℚ) else 1)
          = (nrd g₂ * (if j then (2 : ℚ) else 1)) * (nrd g₁ * (if j₁ then (2 : ℚ) else 1)) := by ring
        _ = ((Ideal.absNorm 𝔟 : ℚ) * (if j₁ then (2 : ℚ) else 1)) *
              ((Ideal.absNorm 𝔭 : ℚ) * (if i then (2 : ℚ) else 1)) := by rw [h2, h1]
        _ = (Ideal.absNorm 𝔭 : ℚ) * (Ideal.absNorm 𝔟 : ℚ) * (if i then (2 : ℚ) else 1) *
              (if j₁ then (2 : ℚ) else 1) := by ring

private lemma absNorm_span_singleton_eq_norm_K {D : ℤ} (hD_neg : D < 0)
    [Fact (¬ IsSquare (D : ℚ))] (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
    (Ideal.absNorm (Ideal.span {α}) : ℚ) = α.1.re ^ 2 - (D : ℚ) * α.1.im ^ 2 := by
  have h1 : (Algebra.norm ℤ α : ℚ) = Algebra.norm ℚ (α : QuadraticAlgebra ℚ (D : ℚ) 0) :=
    Algebra.coe_norm_int α
  have h2 := Algebra.norm_quadraticAlgebra_apply (a := (D : ℚ)) (b := 0) (α : QuadraticAlgebra ℚ (D : ℚ) 0)
  have h3 := QuadraticAlgebra.norm_def (α : QuadraticAlgebra ℚ (D : ℚ) 0)
  have hnorm_eq : (Algebra.norm ℤ α : ℚ) = α.1.re ^ 2 - (D : ℚ) * α.1.im ^ 2 := by
    change (Algebra.norm ℤ α : ℚ) = (α : QuadraticAlgebra ℚ (D : ℚ) 0).re ^ 2 - (D : ℚ) * (α : QuadraticAlgebra ℚ (D : ℚ) 0).im ^ 2
    rw [h1, h2, h3]; ring
  have hnonneg : (0 : ℚ) ≤ α.1.re ^ 2 - (D : ℚ) * α.1.im ^ 2 := by
    have hDq : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
    nlinarith [sq_nonneg α.1.re, sq_nonneg α.1.im]
  have hznonneg : 0 ≤ Algebra.norm ℤ α := by
    exact_mod_cast (by rw [hnorm_eq]; exact hnonneg : (0 : ℚ) ≤ (Algebra.norm ℤ α : ℚ))
  rw [Ideal.absNorm_span_singleton, ← Int.cast_natCast, Int.natAbs_of_nonneg hznonneg, hnorm_eq]

/-- Intertwining ideal bijection at Level 11: if `clKAct11 C ⟦⟨i₁, φ₁⟩⟧ = ⟦⟨i₂, φ₂⟩⟧` and `k > 0`,
then the number of `c ∈ bimod11 i₁ i₂` intertwining `(φ₁, φ₂)` with `nrd c = nrdScale11 i₁ i₂ * k`
equals `Nat.card (𝓞 K)ˣ * GrossGenus.idealClassCount C⁻¹ k`. -/
private lemma card_intertwining_11_eq {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    {i₁ i₂ : Bool} {φ₁ : Emb11 D i₁} {φ₂ : Emb11 D i₂}
    (C : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))
    (hC : clKAct11 hD_neg hD_fund C (⟦⟨i₁, φ₁⟩⟧ : X11 D) = ⟦⟨i₂, φ₂⟩⟧)
    {k : ℕ} (hk : 0 < k) :
    {c ∈ (bimod11 i₁ i₂ : Set B11) |
      φ₁.1 ⟨0, 1⟩ * c = c * φ₂.1 ⟨0, 1⟩ ∧ nrd c = nrdScale11 i₁ i₂ * (k : ℚ)}.ncard =
      Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ *
        GrossGenus.idealClassCount C⁻¹ k := by
  classical
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  obtain ⟨𝔞, rfl⟩ := ClassGroup.mk0_surjective C
  have h𝔞_ne : 𝔞.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2
  rw [clKAct11_mk0] at hC
  obtain ⟨j, g, hg, hL_eq, hφ'⟩ := idealProd11_rep hD_neg hD_fund i₁ φ₁.1 φ₁.2 𝔞.1 h𝔞_ne
  rw [idealAct11_eq_of_rep hD_neg hD_fund 𝔞.1 h𝔞_ne φ₁.2 hg hL_eq hφ'] at hC
  obtain ⟨hj, u, hu⟩ := Quotient.exact hC
  dsimp only at hj u hu
  subst hj
  let h : B11 := (u.1 : B11) * g
  have hu_ne : (u.1 : B11) ≠ 0 := unit_O11_ne_zero j u
  have hh_ne : h ≠ 0 := fun h0 ↦ hg (by
    have := congrArg (invB11 (u.1 : B11) * ·) h0
    rwa [← mul_assoc, invB11_mul hu_ne, one_mul, mul_zero] at this)
  have hinv_h : invB11 h = invB11 g * invB11 (u.1 : B11) := by
    have hmul : h * (invB11 g * invB11 (u.1 : B11)) = 1 := by
      dsimp only [h]; rw [mul_assoc, ← mul_assoc g, mul_invB11 hg, one_mul, mul_invB11 hu_ne]
    have := congrArg (invB11 h * ·) hmul
    rw [← mul_assoc, invB11_mul hh_ne, one_mul, mul_one] at this
    exact this.symm
  have hφ₂_eq : ∀ z, φ₂.1 z = h * φ₁.1 z * invB11 h := fun z ↦ by
    have hz := hu z
    change φ₂.1 z = (u.1 : B11) * (g * φ₁.1 z * invB11 g) * invB11 (u.1 : B11) at hz
    rw [hz, hinv_h]; dsimp only [h]; simp only [mul_assoc]
  have hL_h : idealProd11 φ₁.1 (R11 i₁) 𝔞.1 = (R11 j).map (AddMonoidHom.mulRight h) := by
    rw [hL_eq]
    ext z; constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨a * (u.inv : B11), (mul_mem_R11_iff j _).mpr u.inv.2 a ha, ?_⟩
      change a * (u.inv : B11) * ((u.1 : B11) * g) = a * g
      rw [← mul_assoc, mul_assoc a, show (u.inv : B11) * (u.1 : B11) = 1 from congrArg Subtype.val u.inv_val,
        mul_one]
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a * (u.1 : B11), (mul_mem_R11_iff j _).mpr u.1.2 a ha, mul_assoc a (u.1 : B11) g⟩
  have hnrd_h : nrd h * (if j then (2 : ℚ) else 1) =
      (Ideal.absNorm 𝔞.1 : ℚ) * (if i₁ then (2 : ℚ) else 1) :=
    nrd_idealProd11_rep hD_neg hD_fund 𝔞.1 h𝔞_ne φ₁.2 hh_ne hL_h
  -- Define `𝔞'`: `Ideal.span {2} * 𝔞` if `i₁ = true ∧ j = false`, else `𝔞`.
  have h2_ne_OK : ((2 : ℤ) : 𝓞 K) ≠ 0 := by
    intro h0
    have hre := congrArg (fun x : 𝓞 K ↦ (x : K).re) h0
    change (((2 : ℤ) : K)).re = 0 at hre
    rw [QuadraticAlgebra.re_intCast] at hre; norm_num at hre
  let ideal2 : nonZeroDivisors (Ideal (𝓞 K)) :=
    ⟨Ideal.span {((2 : ℤ) : 𝓞 K)}, mem_nonZeroDivisors_iff_ne_zero.mpr (mt Ideal.span_singleton_eq_bot.mp h2_ne_OK)⟩
  let 𝔞' : nonZeroDivisors (Ideal (𝓞 K)) := if i₁ && !j then ideal2 * 𝔞 else 𝔞
  have h𝔞'_ne : 𝔞'.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞'.2
  have h𝔞'_cls : ClassGroup.mk0 𝔞' = ClassGroup.mk0 𝔞 := by
    dsimp only [𝔞']
    split_ifs
    · rw [map_mul, show ClassGroup.mk0 ideal2 = 1 from by
        rw [ClassGroup.mk0_eq_one_iff]; exact ⟨((2 : ℤ) : 𝓞 K), by simp [Ideal.submodule_span_eq]⟩,
        one_mul]
    · rfl
  have hnorm2 : Ideal.absNorm ideal2.1 = 4 := by
    have hq : (Ideal.absNorm ideal2.1 : ℚ) = 4 := by
      rw [show ideal2.1 = Ideal.span {((2 : ℤ) : 𝓞 K)} from rfl,
        absNorm_span_singleton_eq_norm_K hD_neg]
      change (((2 : ℤ) : K)).re ^ 2 - (D : ℚ) * (((2 : ℤ) : K)).im ^ 2 = 4
      rw [QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]; norm_num
    exact_mod_cast hq
  have hnrd_scale_h : nrdScale11 i₁ j * nrd h = (Ideal.absNorm 𝔞'.1 : ℚ) := by
    dsimp only [𝔞', nrdScale11]
    cases i₁ <;> cases j
    · simp at hnrd_h ⊢; linarith
    · simp at hnrd_h ⊢; linarith
    · simp at hnrd_h
      change 2 * nrd h = (Ideal.absNorm (ideal2.1 * 𝔞.1) : ℚ)
      rw [map_mul, hnorm2, Nat.cast_mul]; push_cast; linarith
    · simp at hnrd_h ⊢; linarith
  have hL_𝔞' : idealProd11 φ₁.1 (R11 i₁) 𝔞'.1 =
      (R11 j).map (AddMonoidHom.mulRight ((if i₁ && !j then (2 : ℚ) else 1) • h)) := by
    dsimp only [𝔞']
    split_ifs with htf
    · change idealProd11 φ₁.1 (R11 i₁) (Ideal.span {((2 : ℤ) : 𝓞 K)} * 𝔞.1) = _
      rw [mul_comm, ← idealProd11_mul_ideal, hL_h,
        idealProd11_span_singleton φ₁.1 ((R11 j).map (AddMonoidHom.mulRight h))
          (fun γ z hz ↦ by
            rw [← hL_h] at hz ⊢
            exact idealProd11_mul_right φ₁.1 (R11 i₁) 𝔞.1 hz γ)
          ((2 : ℤ) : 𝓞 K),
        AddSubgroup.map_map]
      congr 1; ext1 z
      change z * h * φ₁.1 ((2 : ℤ) : K) = z * ((2 : ℚ) • h)
      have h2K : ((2 : ℤ) : K) = (2 : ℚ) • (1 : K) := by
        ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
      rw [h2K, map_smul, map_one, Algebra.mul_smul_comm, mul_one, Algebra.mul_smul_comm]
    · rw [one_smul]; exact hL_h
  -- Characterization of the intertwining set in terms of `α ∈ 𝔞'.1`.
  let Sα : Set (𝓞 K) := { α : 𝓞 K | α ∈ 𝔞'.1 ∧ Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm 𝔞'.1 * k }
  have hbij_α : {c ∈ (bimod11 i₁ j : Set B11) |
      φ₁.1 ⟨0, 1⟩ * c = c * φ₂.1 ⟨0, 1⟩ ∧ nrd c = nrdScale11 i₁ j * (k : ℚ)}.ncard = Sα.ncard := by
    symm
    refine Set.ncard_congr (fun α _ ↦ φ₁.1 α.1 * invB11 h) ?_ ?_ ?_
    · rintro α ⟨hα_mem, hα_norm⟩
      have hcomm : φ₁.1 ⟨0, 1⟩ * (φ₁.1 α.1 * invB11 h) = (φ₁.1 α.1 * invB11 h) * φ₂.1 ⟨0, 1⟩ := by
        rw [hφ₂_eq ⟨0, 1⟩]
        calc φ₁.1 ⟨0, 1⟩ * (φ₁.1 α.1 * invB11 h)
            = φ₁.1 (⟨0, 1⟩ * α.1) * invB11 h := by rw [map_mul, mul_assoc]
          _ = φ₁.1 (α.1 * ⟨0, 1⟩) * invB11 h := by rw [mul_comm]
          _ = φ₁.1 α.1 * (invB11 h * h) * φ₁.1 ⟨0, 1⟩ * invB11 h := by
              rw [invB11_mul hh_ne, mul_one, map_mul, mul_assoc]
          _ = (φ₁.1 α.1 * invB11 h) * (h * φ₁.1 ⟨0, 1⟩ * invB11 h) := by simp only [mul_assoc]
      have hnrd_c : nrd (φ₁.1 α.1 * invB11 h) = nrdScale11 i₁ j * (k : ℚ) := by
        have hnh_pos : 0 < nrd h := nrd_pos_B11 hh_ne
        have hinv_nrd : nrd (invB11 h) = (nrd h)⁻¹ := by
          have h1 : nrd h * nrd (invB11 h) = 1 := by
            rw [← nrd_mul_B11, mul_invB11 hh_ne]; simp [nrd]
          exact eq_inv_of_mul_eq_one_right h1
        rw [nrd_mul_B11, hinv_nrd, nrd_algHom_B11 hD_neg φ₁.1 α.1,
          ← absNorm_span_singleton_eq_norm_K hD_neg α, hα_norm, Nat.cast_mul, ← hnrd_scale_h]
        field_simp [hnh_pos.ne']
      have hc_bim : φ₁.1 α.1 * invB11 h ∈ bimod11 i₁ j := by
        have hle : ∀ z ∈ R11 i₁, z * φ₁.1 α.1 ∈ (R11 j).map (AddMonoidHom.mulRight ((if i₁ && !j then (2 : ℚ) else 1) • h)) := by
          intro z hz
          rw [← hL_𝔞']
          exact AddSubgroup.subset_closure ⟨z, hz, α, hα_mem, rfl⟩
        cases i₁ <;> cases j
        · obtain ⟨a, ha, ha_eq⟩ := hle 1 O1.one_mem
          change a * ((1 : ℚ) • h) = 1 * φ₁.1 α.1 at ha_eq
          rw [one_smul, one_mul] at ha_eq
          have hca : φ₁.1 α.1 * invB11 h = a := by
            rw [← ha_eq, mul_assoc, mul_invB11 hh_ne, mul_one]
          rwa [hca]
        · obtain ⟨a, ha, ha_eq⟩ := hle 1 O1.one_mem
          change a * ((1 : ℚ) • h) = 1 * φ₁.1 α.1 at ha_eq
          rw [one_smul, one_mul] at ha_eq
          have hca : φ₁.1 α.1 * invB11 h = a := by
            rw [← ha_eq, mul_assoc, mul_invB11 hh_ne, mul_one]
          rwa [hca]
        · have hmap : (R11 true).map (AddMonoidHom.mulRight ((1 / 2 : ℚ) • (φ₁.1 α.1 * invB11 h))) ≤ R11 false := by
            rintro _ ⟨z, hz, rfl⟩
            obtain ⟨a, ha, ha_eq⟩ := hle z hz
            change a * ((2 : ℚ) • h) = z * φ₁.1 α.1 at ha_eq
            have heq : z * ((1 / 2 : ℚ) • (φ₁.1 α.1 * invB11 h)) = a := by
              rw [Algebra.mul_smul_comm, ← mul_assoc, ← ha_eq, Algebra.mul_smul_comm,
                Algebra.smul_mul_assoc, mul_assoc, mul_invB11 hh_ne, mul_one, smul_smul]
              norm_num
            change z * ((1 / 2 : ℚ) • (φ₁.1 α.1 * invB11 h)) ∈ R11 false
            rwa [heq]
          have h2 := two_smul_mem_bimod11_of_R11_mul_le false true hmap
          rwa [smul_smul, show (2 : ℚ) * (1 / 2 : ℚ) = 1 by norm_num, one_smul] at h2
        · change φ₁.1 α.1 * invB11 h ∈ O2
          rw [← mul_mem_I12_11_iff_mem_O2]
          intro z hz
          obtain ⟨a, ha, ha_eq⟩ := hle z hz
          change a * ((1 : ℚ) • h) = z * φ₁.1 α.1 at ha_eq
          rw [one_smul] at ha_eq
          have heq : z * (φ₁.1 α.1 * invB11 h) = a := by
            rw [← mul_assoc, ← ha_eq, mul_assoc, mul_invB11 hh_ne, mul_one]
          rwa [heq]
      exact ⟨hc_bim, hcomm, hnrd_c⟩
    · intro α₁ α₂ _ _ heq
      have h1 := congrArg (· * h) heq
      rw [mul_assoc, mul_assoc, invB11_mul hh_ne, mul_one, mul_one] at h1
      exact Subtype.ext (RingHom.injective φ₁.1.toRingHom h1)
    · rintro c ⟨hc_bim, hcomm, hnrd_c⟩
      have hch_comm : (c * h) * φ₁.1 ⟨0, 1⟩ = φ₁.1 ⟨0, 1⟩ * (c * h) := by
        have h1 : h * φ₁.1 ⟨0, 1⟩ = φ₂.1 ⟨0, 1⟩ * h := by
          rw [hφ₂_eq ⟨0, 1⟩, mul_assoc (h * _), invB11_mul hh_ne, mul_one]
        rw [mul_assoc, h1, ← mul_assoc, ← hcomm, mul_assoc]
      obtain ⟨αK, hαK⟩ := centralizer_K_in_B11 hD_neg φ₁.1 hch_comm
      have hle_𝔞' : ∀ z ∈ R11 i₁, z * φ₁.1 αK ∈ idealProd11 φ₁.1 (R11 i₁) 𝔞'.1 := by
        intro z hz
        rw [hL_𝔞', hαK, ← mul_assoc]
        cases i₁ <;> cases j
        · exact ⟨z * c, O1.mul_mem hz hc_bim, by simp⟩
        · exact ⟨z * c, O1_mul_mem_I12_11 hz hc_bim, by simp⟩
        · rcases hc_bim with ⟨y, hy, rfl⟩
          refine ⟨(1 / 2 : ℚ) • (z * star y), I12_11_mul_star_I12_11_div2 hz hy, ?_⟩
          change ((1 / 2 : ℚ) • (z * star y)) * ((2 : ℚ) • h) = (z * star y) * h
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]; norm_num
        · exact ⟨z * c, I12_11_mul_O2 hz hc_bim, by simp⟩
      have hφ_O : φ₁.1 αK ∈ O11 i₁ := by
        rw [← mul_mem_R11_iff i₁]
        intro z hz
        exact idealProd11_le φ₁.1
          (fun γ w hw ↦ (mul_mem_R11_iff i₁ _).mpr (algHom_mem_O11 hD_neg hD_fund i₁ φ₁.1 φ₁.2 γ) w hw)
          𝔞'.1 (hle_𝔞' z hz)
      have hα_int : IsIntegral ℤ αK := by
        obtain ⟨p, hp_monic, hp_eval⟩ := isIntegral_O11 i₁ hφ_O
        refine ⟨p, hp_monic, ?_⟩
        apply RingHom.injective φ₁.1.toRingHom
        rw [map_zero, ← hp_eval]
        have hφ_z : φ₁.1.toRingHom.comp (algebraMap ℤ K) = algebraMap ℤ B11 :=
          RingHom.ext fun n ↦ by simp
        rw [← hφ_z]
        exact Polynomial.hom_eval₂ p (algebraMap ℤ K) φ₁.1.toRingHom αK
      let α : 𝓞 K := ⟨αK, hα_int⟩
      have hα_mem : α ∈ 𝔞'.1 :=
        (mem_ideal_iff_R11_mul_le_idealProd11 hD_neg hD_fund φ₁.2 h𝔞'_ne α).mp hle_𝔞'
      have hα_norm : Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm 𝔞'.1 * k := by
        have hq : (Ideal.absNorm (Ideal.span {α}) : ℚ) = ((Ideal.absNorm 𝔞'.1 * k : ℕ) : ℚ) := by
          rw [absNorm_span_singleton_eq_norm_K hD_neg α, ← nrd_algHom_B11 hD_neg φ₁.1 α.1,
            show φ₁.1 α.1 = c * h from hαK, nrd_mul_B11, hnrd_c, Nat.cast_mul, ← hnrd_scale_h]
          ring
        exact_mod_cast hq
      refine ⟨α, ⟨hα_mem, hα_norm⟩, ?_⟩
      rw [show φ₁.1 α.1 = c * h from hαK, mul_assoc, mul_invB11 hh_ne, mul_one]
  rw [hbij_α]
  -- Now count `Sα.ncard = Nat.card (𝓞 K)ˣ * GrossGenus.idealClassCount (ClassGroup.mk0 𝔞)⁻¹ k`.
  let SI : Finset (nonZeroDivisors (Ideal (𝓞 K))) :=
    (Ideal.absNormFiber (𝓞 K) k).filter (fun I ↦ ClassGroup.mk0 I = (ClassGroup.mk0 𝔞)⁻¹)
  change Sα.ncard = Nat.card (𝓞 K)ˣ * SI.card
  -- For each `I ∈ SI`, `𝔞' * I` is principal of norm `Ideal.absNorm 𝔞' * k`, with `w_K` generators.
  have hgen : ∀ I ∈ SI, ∃ α : 𝓞 K, Ideal.span {α} = 𝔞'.1 * I.1 := by
    intro I hI
    simp only [SI, Finset.mem_filter] at hI
    have h1 : ClassGroup.mk0 (𝔞' * I) = 1 := by
      rw [map_mul, h𝔞'_cls, hI.2, mul_inv_cancel]
    rw [ClassGroup.mk0_eq_one_iff] at h1
    obtain ⟨α, hα⟩ := h1
    exact ⟨α, by simpa only [Ideal.submodule_span_eq, Submonoid.coe_mul] using hα.symm⟩
  let fib : nonZeroDivisors (Ideal (𝓞 K)) → Set (𝓞 K) :=
    fun I ↦ { α : 𝓞 K | Ideal.span {α} = 𝔞'.1 * I.1 }
  have hSα_eq : Sα = ⋃ I ∈ (SI : Set (nonZeroDivisors (Ideal (𝓞 K)))), fib I := by
    ext α
    simp only [Sα, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, fib, SI,
      Finset.mem_filter, Ideal.mem_absNormFiber]
    constructor
    · rintro ⟨hα_mem, hα_norm⟩
      have hle : Ideal.span {α} ≤ 𝔞'.1 := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hα_mem)
      obtain ⟨𝔟, h𝔟_eq⟩ := Ideal.dvd_iff_le.mpr hle
      have h𝔞'_pos : 0 < Ideal.absNorm 𝔞'.1 :=
        Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔞'_ne)
      have h𝔟_norm : Ideal.absNorm 𝔟 = k := by
        have hmul : Ideal.absNorm 𝔞'.1 * Ideal.absNorm 𝔟 = Ideal.absNorm 𝔞'.1 * k := by
          rw [← map_mul, ← h𝔟_eq, hα_norm]
        exact mul_left_cancel₀ h𝔞'_pos.ne' hmul
      have h𝔟_ne : 𝔟 ≠ ⊥ := fun h0 ↦ by rw [h0, Ideal.absNorm_bot] at h𝔟_norm; omega
      let I : nonZeroDivisors (Ideal (𝓞 K)) := ⟨𝔟, mem_nonZeroDivisors_iff_ne_zero.mpr h𝔟_ne⟩
      have hI_cls : ClassGroup.mk0 I = (ClassGroup.mk0 𝔞)⁻¹ := by
        apply eq_inv_of_mul_eq_one_right
        rw [← h𝔞'_cls, ← map_mul, ClassGroup.mk0_eq_one_iff]
        exact ⟨α, by simpa only [Ideal.submodule_span_eq, Submonoid.coe_mul] using h𝔟_eq.symm⟩
      exact ⟨I, ⟨h𝔟_norm, hI_cls⟩, h𝔟_eq⟩
    · rintro ⟨I, ⟨hI_norm, _⟩, hα_eq⟩
      refine ⟨?_, ?_⟩
      · have hle : Ideal.span {α} ≤ 𝔞'.1 := by rw [hα_eq]; exact Ideal.mul_le_left
        exact hle (Ideal.subset_span (Set.mem_singleton α))
      · rw [hα_eq, map_mul, hI_norm]
  have hdisj : Set.PairwiseDisjoint (SI : Set (nonZeroDivisors (Ideal (𝓞 K)))) fib := by
    intro I₁ _ I₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro α h1 h2
    have heq : 𝔞'.1 * I₁.1 = 𝔞'.1 * I₂.1 := h1.symm.trans h2
    exact hne (Subtype.ext (mul_left_cancel₀ h𝔞'_ne heq))
  have hfib_card : ∀ I ∈ SI, (fib I).Finite ∧ (fib I).ncard = Nat.card (𝓞 K)ˣ := by
    intro I hI
    obtain ⟨α₀, hα₀⟩ := hgen I hI
    have hI_ne : I.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.2
    have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ by
      rw [h0, Ideal.span_singleton_zero] at hα₀
      exact (Ideal.mul_eq_bot.mp hα₀.symm).elim h𝔞'_ne hI_ne
    have hfib_eq : fib I = Set.range (fun ε : (𝓞 K)ˣ ↦ (ε : 𝓞 K) * α₀) := by
      ext α; simp only [fib, Set.mem_ofPred_eq, Set.mem_range]
      rw [← hα₀, Ideal.span_singleton_eq_span_singleton]
      constructor
      · rintro ⟨ε, hε⟩
        exact ⟨ε⁻¹, by
          have := congrArg (fun x : 𝓞 K ↦ (ε⁻¹ : (𝓞 K)ˣ) * x) hε
          simpa [mul_comm α, ← mul_assoc] using this.symm⟩
      · rintro ⟨ε, rfl⟩
        exact ⟨ε⁻¹, by rw [mul_comm (ε : 𝓞 K) α₀, mul_assoc, Units.mul_inv, mul_one]⟩
    have hinj : Function.Injective (fun ε : (𝓞 K)ˣ ↦ (ε : 𝓞 K) * α₀) :=
      fun ε₁ ε₂ heq ↦ Units.ext (mul_right_cancel₀ hα₀_ne heq)
    have hfin_u : Finite (𝓞 K)ˣ := by
      apply Nat.finite_of_card_ne_zero
      dsimp only [K]
      have := GrossGenus.card_units_O_D hD_neg hD_fund
      split_ifs at this <;> omega
    rw [hfib_eq]
    refine ⟨Set.finite_range _, ?_⟩
    rw [Set.ncard_range_of_injective hinj]
  rw [hSα_eq]
  have hbi : ∀ (s : Finset (nonZeroDivisors (Ideal (𝓞 K)))),
      Set.PairwiseDisjoint (s : Set (nonZeroDivisors (Ideal (𝓞 K)))) fib →
      (∀ I ∈ s, (fib I).Finite ∧ (fib I).ncard = Nat.card (𝓞 K)ˣ) →
      (⋃ I ∈ (s : Set (nonZeroDivisors (Ideal (𝓞 K)))), fib I).ncard = Nat.card (𝓞 K)ˣ * s.card := by
    intro s
    induction s using Finset.induction with
    | empty => intros; simp
    | @insert a s ha ih =>
      intro hd hf
      rw [Finset.coe_insert, Set.biUnion_insert, Finset.card_insert_of_notMem ha,
        Set.ncard_union_eq
          (by
            rw [Set.disjoint_iUnion₂_right]
            intro I hI
            exact hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hI) (fun h ↦ ha (h ▸ hI)))
          (hf a (Finset.mem_insert_self a s)).1
          (s.finite_toSet.biUnion fun I hI ↦ (hf I (Finset.mem_insert_of_mem hI)).1)]
      rw [ih (hd.subset (Finset.subset_insert a s))
          (fun I hI ↦ hf I (Finset.mem_insert_of_mem hI)),
        (hf a (Finset.mem_insert_self a s)).2]
      ring
  exact hbi SI hdisj hfib_card

/-! ### Section 4c: Conjugation on `Cl(K)`, `CW11`, and the two boundary sums -/

private noncomputable def conjOK {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] :
    𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) ≃+* 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) where
  toFun α := ⟨conjK D α.1, by
    obtain ⟨p, hp_monic, hp_eval⟩ := α.2
    refine ⟨p, hp_monic, ?_⟩
    have h1 := congrArg (conjK D) hp_eval
    rw [map_zero] at h1
    have hc : (conjK D).toRingHom.comp (algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0)) =
        algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0) :=
      RingHom.ext fun n ↦ by simp
    rw [← h1, ← hc]
    exact (Polynomial.hom_eval₂ p (algebraMap ℤ _) (conjK D).toRingHom α.1).symm⟩
  invFun α := ⟨conjK D α.1, by
    obtain ⟨p, hp_monic, hp_eval⟩ := α.2
    refine ⟨p, hp_monic, ?_⟩
    have h1 := congrArg (conjK D) hp_eval
    rw [map_zero] at h1
    have hc : (conjK D).toRingHom.comp (algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0)) =
        algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0) :=
      RingHom.ext fun n ↦ by simp
    rw [← h1, ← hc]
    exact (Polynomial.hom_eval₂ p (algebraMap ℤ _) (conjK D).toRingHom α.1).symm⟩
  left_inv α := Subtype.ext (by
    change conjK D (conjK D α.1) = α.1
    ext <;> simp [conjK])
  right_inv α := Subtype.ext (by
    change conjK D (conjK D α.1) = α.1
    ext <;> simp [conjK])
  map_mul' α β := Subtype.ext (map_mul (conjK D) α.1 β.1)
  map_add' α β := Subtype.ext (map_add (conjK D) α.1 β.1)

private lemma conjOK_invol {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : conjOK (conjOK α) = α :=
  conjOK.left_inv α

private noncomputable def conjIdeal {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :=
  𝔞.map (conjOK (D := D)).toRingHom

private lemma mem_conjIdeal_iff {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))
    (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
    α ∈ conjIdeal 𝔞 ↔ conjOK α ∈ 𝔞 := by
  change α ∈ 𝔞.map (conjOK (D := D)).toRingHom ↔ conjOK α ∈ 𝔞
  have hsurj : Function.Surjective (conjOK (D := D)).toRingHom := conjOK.surjective
  constructor
  · intro h
    rw [Ideal.mem_map_iff_of_surjective _ hsurj] at h
    rcases h with ⟨β, hβ, rfl⟩
    change conjOK (conjOK β) ∈ 𝔞
    rwa [conjOK_invol]
  · intro h
    rw [Ideal.mem_map_iff_of_surjective _ hsurj]
    exact ⟨conjOK α, h, conjOK_invol α⟩

private lemma conjIdeal_mul {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 𝔟 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    conjIdeal (𝔞 * 𝔟) = conjIdeal 𝔞 * conjIdeal 𝔟 :=
  Ideal.map_mul _ 𝔞 𝔟

private lemma conjIdeal_span_int {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] (m : ℤ) :
    conjIdeal (Ideal.span {((m : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) =
      Ideal.span {((m : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
  rw [conjIdeal, Ideal.map_span, Set.image_singleton, map_intCast]

private lemma mul_conjIdeal_isPrincipal {D : ℤ} (hD_neg : D < 0)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥) :
    Submodule.IsPrincipal (𝔞 * conjIdeal 𝔞) := by
  suffices h : ∀ n : ℕ, ∀ (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))),
      𝔞 ≠ ⊥ → Ideal.absNorm 𝔞 = n → Submodule.IsPrincipal (𝔞 * conjIdeal 𝔞) by
    exact h (Ideal.absNorm 𝔞) 𝔞 h𝔞 rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝔞 h𝔞 hn
    by_cases htop : 𝔞 = ⊤
    · subst htop
      have hconj_top : conjIdeal (⊤ : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) = ⊤ := by
        rw [eq_top_iff]; intro x _; rw [mem_conjIdeal_iff]; exact Submodule.mem_top
      rw [hconj_top, Ideal.mul_top]
      exact ⟨1, by simp [Ideal.submodule_span_eq]⟩
    · obtain ⟨𝔭, h𝔭_max, h𝔞_le_𝔭⟩ := Ideal.exists_le_maximal 𝔞 htop
      have h𝔭_prime : 𝔭.IsPrime := h𝔭_max.isPrime
      have h𝔭_ne_bot : 𝔭 ≠ ⊥ := fun h0 ↦ h𝔞 (le_bot_iff.mp (h0 ▸ h𝔞_le_𝔭))
      have h𝔭_ne_top : 𝔭 ≠ ⊤ := h𝔭_max.ne_top
      obtain ⟨𝔟, h𝔞_eq⟩ := Ideal.dvd_iff_le.mpr h𝔞_le_𝔭
      have h𝔟_ne : 𝔟 ≠ ⊥ := fun h0 ↦ h𝔞 (by rw [h𝔞_eq, h0, Ideal.mul_bot])
      -- First prove `𝔭 * conjIdeal 𝔭` is principal.
      have h𝔭_princ : Submodule.IsPrincipal (𝔭 * conjIdeal 𝔭) := by
        have hpos_p : 0 < Ideal.absNorm 𝔭 :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔭_ne_bot)
        have hgt1_p : 1 < Ideal.absNorm 𝔭 := by
          have : Ideal.absNorm 𝔭 ≠ 1 := fun h1 ↦ h𝔭_ne_top (Ideal.absNorm_eq_one_iff.mp h1)
          omega
        obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Ideal.absNorm 𝔭 ≠ 1)
        have hq_mem : ((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
          have hN_mem : ((Ideal.absNorm 𝔭 : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 :=
            Ideal.absNorm_mem 𝔭
          have hmem_of_pow : ∀ m : ℕ, 0 < m → ((m : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 →
              ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ ((p : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
            intro m
            induction m using Nat.strong_induction_on with
            | ind m ihm =>
              intro hm hmem
              by_cases hm1 : m = 1
              · subst hm1; exfalso; rw [Nat.cast_one] at hmem
                exact h𝔭_ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 hmem isUnit_one)
              · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
                obtain ⟨k, rfl⟩ := hpm
                rw [Nat.cast_mul] at hmem
                rcases h𝔭_prime.mem_or_mem hmem with hp_mem | hk_mem
                · exact ⟨p, hp, dvd_mul_right p k, hp_mem⟩
                · have hk_pos : 0 < k := Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hm)
                  have hk_lt : k < p * k := lt_mul_of_one_lt_left hk_pos hp.one_lt
                  obtain ⟨p', hp', hp'k, hp'mem⟩ := ihm k hk_lt hk_pos hk_mem
                  exact ⟨p', hp', dvd_mul_of_dvd_right hp'k p, hp'mem⟩
          obtain ⟨p₀, hp₀, _, hp₀_mem⟩ := hmem_of_pow (Ideal.absNorm 𝔭) hpos_p hN_mem
          have h𝔭_le_p₀ : Ideal.span {((p₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} ≤ 𝔭 :=
            Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp₀_mem)
          have hdvd_norm : Ideal.absNorm 𝔭 ∣ Ideal.absNorm (Ideal.span {((p₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) :=
            Ideal.absNorm_dvd_absNorm_of_le h𝔭_le_p₀
          have hnorm_p₀ : Ideal.absNorm (Ideal.span {((p₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) = p₀ ^ 2 := by
            have hq_norm : (Ideal.absNorm (Ideal.span {((p₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) : ℚ) = (p₀ : ℚ) ^ 2 := by
              rw [absNorm_span_singleton_eq_norm_K hD_neg]
              change (((p₀ : ℕ) : QuadraticAlgebra ℚ (D : ℚ) 0)).re ^ 2 -
                (D : ℚ) * (((p₀ : ℕ) : QuadraticAlgebra ℚ (D : ℚ) 0)).im ^ 2 = (p₀ : ℚ) ^ 2
              rw [QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]; ring
            exact_mod_cast hq_norm
          rw [hnorm_p₀] at hdvd_norm
          have hq_eq : q = p₀ :=
            (Nat.prime_dvd_prime_iff_eq hq_prime hp₀).mp (hq_prime.dvd_of_dvd_pow (dvd_trans hq_dvd hdvd_norm))
          simpa [hq_eq] using hp₀_mem
        have hq_le : Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} ≤ 𝔭 :=
          Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_mem)
        obtain ⟨𝔮, hq_eq⟩ := Ideal.dvd_iff_le.mpr hq_le
        have hnorm_q : Ideal.absNorm (Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) = q ^ 2 := by
          have hq_norm : (Ideal.absNorm (Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) : ℚ) = (q : ℚ) ^ 2 := by
            rw [absNorm_span_singleton_eq_norm_K hD_neg]
            change (((q : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0)).re ^ 2 -
              (D : ℚ) * (((q : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0)).im ^ 2 = (q : ℚ) ^ 2
            rw [QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]; push_cast; ring
          exact_mod_cast hq_norm
        by_cases h𝔮_top : 𝔮 = ⊤
        · rw [h𝔮_top, Ideal.mul_top] at hq_eq
          rw [← hq_eq, conjIdeal_span_int, Ideal.span_singleton_mul_span_singleton]
          exact ⟨((q : ℤ) : 𝓞 _) * ((q : ℤ) : 𝓞 _), by simp [Ideal.submodule_span_eq]⟩
        · have h𝔮_ne : 𝔮 ≠ ⊥ := fun h0 ↦ by
            rw [h0, Ideal.mul_bot] at hq_eq
            have : Ideal.absNorm (Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) = 0 := by
              rw [hq_eq, Ideal.absNorm_bot]
            rw [hnorm_q] at this; exact pow_ne_zero 2 hq_prime.ne_zero this
          -- `conjIdeal 𝔭` divides `Ideal.span {q} = 𝔭 * 𝔮` and is prime, so `conjIdeal 𝔭 = 𝔭` or `𝔮`.
          have hconj_eq : conjIdeal 𝔭 = 𝔮 := by
            have hconj_prime : (conjIdeal 𝔭).IsPrime := by
              rw [Ideal.isPrime_iff]
              refine ⟨fun htop' ↦ h𝔭_ne_top (by
                rw [eq_top_iff]; intro x _; have := htop' ▸ (Submodule.mem_top : conjOK x ∈ ⊤)
                rwa [mem_conjIdeal_iff, conjOK_invol] at this), fun {x y} hxy ↦ ?_⟩
              rw [mem_conjIdeal_iff, map_mul] at hxy
              rcases h𝔭_prime.mem_or_mem hxy with hx | hy
              · left; rwa [mem_conjIdeal_iff]
              · right; rwa [mem_conjIdeal_iff]
            have hle_conj : 𝔭 * 𝔮 ≤ conjIdeal 𝔭 := by
              rw [← hq_eq, ← conjIdeal_span_int q, hq_eq, conjIdeal_mul]
              exact Ideal.mul_le_left
            have h𝔮_max : 𝔮.IsMaximal := by
              have hmul_n : Ideal.absNorm 𝔭 * Ideal.absNorm 𝔮 = q ^ 2 := by
                rw [← map_mul, ← hq_eq, hnorm_q]
              have hq_norm_eq : Ideal.absNorm 𝔮 = q := by
                have hgt1_q : 1 < Ideal.absNorm 𝔮 := by
                  have hpos_q : 0 < Ideal.absNorm 𝔮 :=
                    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔮_ne)
                  have hne1 : Ideal.absNorm 𝔮 ≠ 1 := fun h1 ↦ h𝔮_top (Ideal.absNorm_eq_one_iff.mp h1)
                  omega
                rcases (Nat.dvd_prime_pow hq_prime).mp ⟨Ideal.absNorm 𝔭, by rw [mul_comm, hmul_n]⟩ with ⟨e, he, heq⟩
                rw [heq] at hmul_n hgt1_q ⊢
                have he1 : e = 1 := by
                  by_contra hne
                  interval_cases e
                  · simp at hgt1_q
                  · exact hne rfl
                  · rw [pow_two] at hmul_n
                    have : Ideal.absNorm 𝔭 = 1 := by nlinarith [hq_prime.pos]
                    omega
                simp [he1]
              obtain ⟨𝔪, h𝔪_max, h𝔮_le⟩ := Ideal.exists_le_maximal 𝔮 h𝔮_top
              have hdvd : Ideal.absNorm 𝔪 ∣ Ideal.absNorm 𝔮 := Ideal.absNorm_dvd_absNorm_of_le h𝔮_le
              rw [hq_norm_eq] at hdvd
              rcases hq_prime.eq_one_or_self_of_dvd _ hdvd with h1 | heq
              · exact absurd (Ideal.absNorm_eq_one_iff.mp h1) h𝔪_max.ne_top
              · have h𝔪_eq : 𝔮 = 𝔪 := by
                  obtain ⟨𝔠, h𝔠⟩ := Ideal.dvd_iff_le.mpr h𝔮_le
                  have hnorm_c : Ideal.absNorm 𝔠 = 1 := by
                    have : Ideal.absNorm 𝔮 = Ideal.absNorm 𝔪 * Ideal.absNorm 𝔠 := by rw [h𝔠, map_mul]
                    rw [hq_norm_eq, heq] at this
                    exact mul_left_cancel₀ hq_prime.ne_zero (by linarith)
                  rw [h𝔠, Ideal.absNorm_eq_one_iff.mp hnorm_c, Ideal.mul_top]
                rwa [h𝔪_eq]
            rcases hconj_prime.mul_le.mp hle_conj with hle_p | hle_q
            · have hpeq : 𝔭 = conjIdeal 𝔭 := h𝔭_max.eq_of_le hconj_prime.ne_top hle_p
              by_cases hpq : 𝔭 = 𝔮
              · rw [← hpeq, hpq]
              · exfalso
                have hnot_le : ¬ (𝔭 ≤ 𝔮) := fun hle ↦ hpq (h𝔭_max.eq_of_le h𝔮_max.ne_top hle)
                obtain ⟨α, hα_p, hα_nq⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
                have hconj_α : conjOK α ∈ 𝔭 := by rw [hpeq, mem_conjIdeal_iff, conjOK_invol]; exact hα_p
                have hnorm_int : ∃ k : ℤ, α * conjOK α = ((k : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) := by
                  refine ⟨Algebra.norm ℤ α, Subtype.ext ?_⟩
                  have h1 : (Algebra.norm ℤ α : ℚ) = α.1.re ^ 2 - (D : ℚ) * α.1.im ^ 2 := by
                    have ha := Algebra.coe_norm_int α
                    have hb := Algebra.norm_quadraticAlgebra_apply (a := (D : ℚ)) (b := 0) (α : QuadraticAlgebra ℚ (D : ℚ) 0)
                    have hc := QuadraticAlgebra.norm_def (α : QuadraticAlgebra ℚ (D : ℚ) 0)
                    change (Algebra.norm ℤ α : ℚ) = (α : QuadraticAlgebra ℚ (D : ℚ) 0).re ^ 2 -
                      (D : ℚ) * (α : QuadraticAlgebra ℚ (D : ℚ) 0).im ^ 2
                    rw [ha, hb, hc]; ring
                  change α.1 * conjK D α.1 = ((Algebra.norm ℤ α : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0)
                  ext
                  · simp [conjK, QuadraticAlgebra.re_intCast, h1]; ring
                  · simp [conjK, QuadraticAlgebra.im_intCast]; ring
                obtain ⟨k, hk⟩ := hnorm_int
                have hk_mem : ((k : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
                  rw [← hk]; exact Ideal.mul_mem_right (conjOK α) 𝔭 hα_p
                have hq_dvd_k : (q : ℤ) ∣ k := by
                  by_contra hndvd
                  have hcop : IsCoprime (q : ℤ) k :=
                    (Int.prime_iff_natAbs_prime.mpr (by simpa using hq_prime)).coprime_iff_not_dvd.mpr hndvd
                  obtain ⟨a, b, hab⟩ := hcop
                  have h1_mem : (1 : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
                    have hcast : (1 : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) =
                        ((a : ℤ) : 𝓞 _) * ((q : ℤ) : 𝓞 _) + ((b : ℤ) : 𝓞 _) * ((k : ℤ) : 𝓞 _) := by
                      exact_mod_cast hab.symm
                    rw [hcast]
                    exact Ideal.add_mem 𝔭 (Ideal.mul_mem_left 𝔭 _ hq_mem) (Ideal.mul_mem_left 𝔭 _ hk_mem)
                  exact h𝔭_ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 h1_mem isUnit_one)
                obtain ⟨t, ht⟩ := hq_dvd_k
                have hprod_q : α * conjOK α ∈ 𝔮 := by
                  have hmem_span : α * conjOK α ∈ Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
                    rw [hk, ht, Int.cast_mul, Ideal.mem_span_singleton]; exact ⟨((t : ℤ) : 𝓞 _), rfl⟩
                  rw [hq_eq] at hmem_span
                  exact Ideal.mul_le_right hmem_span
                have hconj_q : conjOK α ∈ 𝔮 := (h𝔮_max.isPrime.mem_or_mem hprod_q).resolve_left hα_nq
                have hcop_pq : IsCoprime 𝔭 𝔮 := by
                  rw [Ideal.isCoprime_iff_sup_eq]
                  by_contra hne
                  have heq : 𝔭 = 𝔭 ⊔ 𝔮 := h𝔭_max.eq_of_le hne le_sup_left
                  have hqp : 𝔮 ≤ 𝔭 := heq ▸ le_sup_right
                  exact hpq (h𝔮_max.eq_of_le h𝔭_max.ne_top hqp).symm
                have hinf_eq : 𝔭 ⊓ 𝔮 = Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
                  rw [hq_eq]; exact (Ideal.mul_eq_inf_of_isCoprime hcop_pq).symm
                have hconj_span : conjOK α ∈ Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
                  rw [← hinf_eq]; exact ⟨hconj_α, hconj_q⟩
                have hα_span : α ∈ Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
                  rw [← conjIdeal_span_int q, mem_conjIdeal_iff]; exact hconj_span
                rw [hq_eq] at hα_span
                exact hα_nq (Ideal.mul_le_right hα_span)
            · exact (h𝔮_max.eq_of_le hconj_prime.ne_top hle_q).symm
          rw [hconj_eq, ← hq_eq]
          exact ⟨((q : ℤ) : 𝓞 _), by simp [Ideal.submodule_span_eq]⟩
      -- By induction hypothesis `𝔟 * conjIdeal 𝔟` is principal, hence `𝔞 * conjIdeal 𝔞` is principal!
      have h𝔟_lt : Ideal.absNorm 𝔟 < n := by
        rw [← hn, h𝔞_eq, map_mul]
        have hpos_b : 0 < Ideal.absNorm 𝔟 := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔟_ne)
        have hpos_p : 0 < Ideal.absNorm 𝔭 := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔭_ne_bot)
        have hne1 : Ideal.absNorm 𝔭 ≠ 1 := fun h1 ↦ h𝔭_ne_top (Ideal.absNorm_eq_one_iff.mp h1)
        exact lt_mul_of_one_lt_left hpos_b (by omega)
      obtain ⟨γ₁, hγ₁⟩ := h𝔭_princ
      obtain ⟨γ₂, hγ₂⟩ := ih (Ideal.absNorm 𝔟) h𝔟_lt 𝔟 h𝔟_ne rfl
      refine ⟨γ₁ * γ₂, ?_⟩
      rw [h𝔞_eq, conjIdeal_mul, show (𝔭 * 𝔟) * (conjIdeal 𝔭 * conjIdeal 𝔟) =
        (𝔭 * conjIdeal 𝔭) * (𝔟 * conjIdeal 𝔟) by ring]
      simp only [Ideal.submodule_span_eq] at hγ₁ hγ₂ ⊢
      rw [hγ₁, hγ₂, Ideal.span_singleton_mul_span_singleton]

private lemma classGroup_mk0_conjIdeal {D : ℤ} (hD_neg : D < 0)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))) :
    let hne : conjIdeal 𝔞.1 ≠ ⊥ := by
      intro h0
      have h𝔞_ne : 𝔞.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔞_ne
      have : conjOK x ∈ (⊥ : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) := by
        rw [← h0, mem_conjIdeal_iff, conjOK_invol]; exact hx
      rw [Ideal.mem_bot] at this
      exact hx0 (by rw [← conjOK_invol x, this, map_zero])
    ClassGroup.mk0 ⟨conjIdeal 𝔞.1, mem_nonZeroDivisors_iff_ne_zero.mpr hne⟩ = (ClassGroup.mk0 𝔞)⁻¹ := by
  intro hne
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  exact mul_conjIdeal_isPrincipal hD_neg 𝔞.1 (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2)

private lemma conjX11_clKAct11 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (x : X11 D) :
    conjX11 D (clKAct11 hD_neg hD_fund A x) = clKAct11 hD_neg hD_fund A⁻¹ (conjX11 D x) := by
  obtain ⟨𝔞, rfl⟩ := ClassGroup.mk0_surjective A
  have h𝔞_ne : 𝔞.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2
  have hconj_ne : conjIdeal 𝔞.1 ≠ ⊥ := by
    intro h0
    obtain ⟨γ, hγ, hγ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔞_ne
    have : conjOK γ ∈ (⊥ : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) := by
      rw [← h0, mem_conjIdeal_iff, conjOK_invol]; exact hγ
    rw [Ideal.mem_bot] at this
    exact hγ0 (by rw [← conjOK_invol γ, this, map_zero])
  let 𝔞' : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :=
    ⟨conjIdeal 𝔞.1, mem_nonZeroDivisors_iff_ne_zero.mpr hconj_ne⟩
  rw [← classGroup_mk0_conjIdeal hD_neg 𝔞]
  induction x using Quotient.ind with
  | _ x =>
    rcases x with ⟨i, φ, hφ⟩
    rw [clKAct11_mk0, clKAct11_mk0]
    obtain ⟨j, g, hg, hL_eq, hφ'⟩ := idealProd11_rep hD_neg hD_fund i φ hφ 𝔞.1 h𝔞_ne
    rw [idealAct11_eq_of_rep hD_neg hD_fund 𝔞.1 h𝔞_ne hφ hg hL_eq hφ']
    have hL_conj : idealProd11 (φ.comp (conjK D)) (R11 i) 𝔞'.1 = (R11 j).map (AddMonoidHom.mulRight g) := by
      rw [← hL_eq]
      refine le_antisymm ?_ ?_
      · rw [idealProd11, AddSubgroup.closure_le]
        rintro _ ⟨z, hz, γ, hγ, rfl⟩
        rw [mem_conjIdeal_iff] at hγ
        exact AddSubgroup.subset_closure ⟨z, hz, conjOK γ, hγ, rfl⟩
      · rw [idealProd11, AddSubgroup.closure_le]
        rintro _ ⟨z, hz, γ, hγ, rfl⟩
        have hγ' : conjOK γ ∈ 𝔞'.1 := by
          change conjOK γ ∈ conjIdeal 𝔞.1
          rw [mem_conjIdeal_iff, conjOK_invol]; exact hγ
        refine AddSubgroup.subset_closure ⟨z, hz, conjOK γ, hγ', ?_⟩
        change z * φ γ.1 = z * φ (conjK D (conjK D γ.1))
        have hinv : conjK D (conjK D γ.1) = γ.1 := by ext <;> simp [conjK]
        rw [hinv]
    have hφ_conj : (φ.comp (conjK D)) (omegaD D) ∈ O11 i := by
      rw [AlgHom.comp_apply, conjK_omegaD, map_sub, map_intCast]
      exact (O11 i).sub_mem (intCast_mem (O11 i) D) hφ
    have hφ'_conj : ((conjB11 hg).toAlgHom.comp (φ.comp (conjK D))) (omegaD D) ∈ O11 j := by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, conjK_omegaD, map_sub, map_intCast, map_sub, map_intCast]
      exact (O11 j).sub_mem (intCast_mem (O11 j) D) hφ'
    change conjX11 D ⟦⟨j, ⟨(conjB11 hg).toAlgHom.comp φ, hφ'⟩⟩⟧ =
      idealAct11 hD_neg hD_fund 𝔞'.1 hconj_ne ⟦⟨i, ⟨φ.comp (conjK D), hφ_conj⟩⟩⟧
    rw [idealAct11_eq_of_rep hD_neg hD_fund 𝔞'.1 hconj_ne hφ_conj hg hL_conj hφ'_conj]
    rfl

/-- The canonical class `C_W ∈ Cl(K)` with `clKAct11 C_W baseX11 = tau11 (conjX11 baseX11)`. -/
private noncomputable def CW11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :=
  (clK_equiv_X11Pos hD_neg hD_fund hχ11).symm
    ⟨tau11 D (conjX11 D (baseX11 hD_neg hD_fund hχ11)),
      tau11_conjX11_mem_X11Pos hD_neg hD_fund hχ11⟩

private lemma clKAct11_CW11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    clKAct11 hD_neg hD_fund (CW11 hD_neg hD_fund hχ11) (baseX11 hD_neg hD_fund hχ11) =
      tau11 D (conjX11 D (baseX11 hD_neg hD_fund hχ11)) :=
  congrArg Subtype.val ((clK_equiv_X11Pos hD_neg hD_fund hχ11).apply_symm_apply _)

private lemma tau11_conjX11_clKAct11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1)
    (B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    tau11 D (conjX11 D (clKAct11 hD_neg hD_fund B (baseX11 hD_neg hD_fund hχ11))) =
      clKAct11 hD_neg hD_fund (CW11 hD_neg hD_fund hχ11 * B⁻¹) (baseX11 hD_neg hD_fund hχ11) := by
  rw [conjX11_clKAct11, clKAct11_tau11, ← clKAct11_CW11, ← clKAct11_mul]

private lemma sum_idealClassCount_eq_rK {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    {m : ℕ} (_hm : 0 < m) :
    ∑ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
        (GrossGenus.idealClassCount A m : ℂ) =
      RankinSelbergOne.rK hD_fund m := by
  have h1 := GrossGenus.sum_genusChar_idealClassCount_eq_rGenus hD_neg hD_fund
    (S := ∅) (Finset.empty_subset _) (n := m)
  have hchi_empty : ∀ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
      (GrossGenus.genusCharClassGroup hD_neg hD_fund (S := ∅) (Finset.empty_subset _) A : ℂ) = 1 := by
    intro A
    rw [GrossGenus.genusCharClassGroup_eq_prod_singleton hD_neg hD_fund (Finset.empty_subset _)]
    simp
  simp_rw [hchi_empty, one_mul] at h1
  rw [h1]
  have hprod : ∏ P ∈ (∅ : Finset ℤ), P = 1 := rfl
  have hsdiff : GrossGenus.primeDiscrsOf hD_fund \ ∅ = GrossGenus.primeDiscrsOf hD_fund := Finset.sdiff_empty
  have hD2 : ∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund \ ∅, Q = D := by
    rw [hsdiff]; exact GrossGenus.primeDiscrsOf_prod hD_fund
  rw [← GrossGenus.rGenus_one_left hD_fund m]
  simp only [GrossGenus.rGenus]
  have hchi_congr : ∀ (E₁ E₂ : ℤ) [NeZero E₁.natAbs] [NeZero E₂.natAbs]
      (h₁ : Int.IsFundamentalDiscr E₁) (h₂ : Int.IsFundamentalDiscr E₂) (_ : E₁ = E₂) (k : ℕ),
      TauTrack.S75.TwistFricke.chiD h₁ (k : ZMod E₁.natAbs) =
        TauTrack.S75.TwistFricke.chiD h₂ (k : ZMod E₂.natAbs) := by
    rintro E₁ E₂ _ _ h₁ h₂ rfl k; rfl
  let : NeZero (∏ P ∈ (∅ : Finset ℤ), P).natAbs := by simp; infer_instance
  let : NeZero (∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund \ ∅, Q).natAbs := by
    rw [hD2]; infer_instance
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  congr 1
  exact hchi_congr _ _ _ _ hD2 (m / d)

/-! ### Section 4d: Orthogonal splitting partition and the two boundary sums -/

/-- The gluing set of pairs `(c₁, c₂)` of intertwiners of norms `(n₁, n₂)` that glue to an
element `b ∈ bimod11 i₁ i₂` via `δ₁ * b = c₁ + c₂ * j11`. -/
private def GluingSet11 {D : ℤ} {i₁ i₂ : Bool} (φ₁ : Emb11 D i₁) (φ₂ : Emb11 D i₂)
    (n₁ n₂ : ℕ) : Set (B11 × B11) :=
  { p | p.1 ∈ bimod11 i₁ i₂ ∧ p.2 ∈ bimod11 i₁ i₂ ∧
    φ₁.1 ⟨0, 1⟩ * p.1 = p.1 * φ₂.1 ⟨0, 1⟩ ∧
    φ₁.1 ⟨0, 1⟩ * (p.2 * j11) = -(p.2 * j11) * φ₂.1 ⟨0, 1⟩ ∧
    nrd p.1 = nrdScale11 i₁ i₂ * (n₁ : ℚ) ∧
    nrd p.2 = nrdScale11 i₁ i₂ * (n₂ : ℚ) ∧
    ∃ b ∈ bimod11 i₁ i₂, φ₁.1 ⟨0, 1⟩ * b = p.1 + p.2 * j11 }

private lemma two_smul_omegaD_sub_D {D : ℤ} :
    (2 : ℚ) • omegaD D - ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) = ⟨0, 1⟩ := by
  ext
  · simp [omegaD]; ring
  · simp [omegaD]

private lemma phi_delta_sq {D : ℤ} (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] B11) :
    φ ⟨0, 1⟩ * φ ⟨0, 1⟩ = ((D : ℚ) : B11) := by
  rw [← map_mul, show (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) * ⟨0, 1⟩ =
      algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) (D : ℚ) by ext <;> simp,
    AlgHom.commutes]
  ext <;> simp

private lemma bimod11_shell_finite (i₁ i₂ : Bool) (m : ℕ) :
    {b ∈ (bimod11 i₁ i₂ : Set B11) | nrd b = nrdScale11 i₁ i₂ * (m : ℚ)}.Finite := by
  -- Use `gram.lattice.vectorsOfNorm` finiteness via our coordinate bijections.
  have hfin_O1 : ∀ k : ℕ, {b ∈ (O1 : Set B11) | nrd b = (k : ℚ)}.Finite := fun k ↦ by
    have h1 := TauTrack.GrossZagier.gram1.isPosDef_lattice.finite_vectorsOfNorm (2 * (k : ℚ))
    let e := TauCeti.IntegralLattice.ofGramMatrixBasisFunEquiv
      TauTrack.GrossZagier.gram1.G TauTrack.GrossZagier.gram1.symm
    have hsub : {b ∈ (O1 : Set B11) | nrd b = (k : ℚ)} ⊆
        (fun v : TauTrack.GrossZagier.gram1.lattice ↦ ofCoord TauTrack.GrossZagier.basisO1 (e.symm v)) ''
          (TauTrack.GrossZagier.gram1.lattice.vectorsOfNorm (2 * (k : ℚ))) := by
      rintro b ⟨⟨x, rfl⟩, hnb⟩
      refine ⟨e x, ?_, by simp [e]⟩
      change TauTrack.GrossZagier.gram1.lattice.norm (e x : Fin 4 → ℚ) = 2 * (k : ℚ)
      dsimp only [TauTrack.GrossZagier.GramPrime.lattice]
      rw [TauCeti.IntegralLattice.coe_ofGramMatrixBasisFunEquiv_apply,
        TauCeti.IntegralLattice.norm_ofGramMatrix_basisFun_intCast]
      have hq : ((dotProduct (Matrix.vecMul x TauTrack.GrossZagier.gram1.G) x : ℤ) : ℚ) =
          2 * nrd (ofCoord TauTrack.GrossZagier.basisO1 x) := by
        simp [nrd, TauTrack.GrossZagier.ofCoord_O1, TauTrack.GrossZagier.gram1,
          dotProduct, Matrix.vecMul, Fin.sum_univ_four]; ring
      rw [hq, hnb]
    exact (h1.image _).subset hsub
  have hfin_O2 : ∀ k : ℕ, {b ∈ (O2 : Set B11) | nrd b = (k : ℚ)}.Finite := fun k ↦ by
    have h1 := TauTrack.GrossZagier.gram2.isPosDef_lattice.finite_vectorsOfNorm (2 * (k : ℚ))
    let e := TauCeti.IntegralLattice.ofGramMatrixBasisFunEquiv
      TauTrack.GrossZagier.gram2.G TauTrack.GrossZagier.gram2.symm
    have hsub : {b ∈ (O2 : Set B11) | nrd b = (k : ℚ)} ⊆
        (fun v : TauTrack.GrossZagier.gram2.lattice ↦ ofCoord TauTrack.GrossZagier.basisO2 (e.symm v)) ''
          (TauTrack.GrossZagier.gram2.lattice.vectorsOfNorm (2 * (k : ℚ))) := by
      rintro b ⟨⟨x, rfl⟩, hnb⟩
      refine ⟨e x, ?_, by simp [e]⟩
      change TauTrack.GrossZagier.gram2.lattice.norm (e x : Fin 4 → ℚ) = 2 * (k : ℚ)
      dsimp only [TauTrack.GrossZagier.GramPrime.lattice]
      rw [TauCeti.IntegralLattice.coe_ofGramMatrixBasisFunEquiv_apply,
        TauCeti.IntegralLattice.norm_ofGramMatrix_basisFun_intCast]
      have hq : ((dotProduct (Matrix.vecMul x TauTrack.GrossZagier.gram2.G) x : ℤ) : ℚ) =
          2 * nrd (ofCoord TauTrack.GrossZagier.basisO2 x) := by
        simp [nrd, TauTrack.GrossZagier.ofCoord_O2, TauTrack.GrossZagier.gram2,
          dotProduct, Matrix.vecMul, Fin.sum_univ_four]; ring
      rw [hq, hnb]
    exact (h1.image _).subset hsub
  cases i₁ <;> cases i₂
  · simpa [bimod11, nrdScale11] using hfin_O1 m
  · exact (hfin_O1 (2 * m)).subset fun b ⟨hb, hnb⟩ ↦
      ⟨I12_11_le_O1 hb, by simp only [nrdScale11, Bool.false_eq_true, ↓reduceIte] at hnb; push_cast; exact hnb⟩
  · have h1 : {b ∈ (bimod11 false true : Set B11) | nrd b = nrdScale11 false true * (m : ℚ)}.Finite :=
      (hfin_O1 (2 * m)).subset fun b ⟨hb, hnb⟩ ↦
        ⟨I12_11_le_O1 hb, by simp only [nrdScale11, Bool.false_eq_true, ↓reduceIte] at hnb; push_cast; exact hnb⟩
    refine (h1.image star).subset ?_
    rintro _ ⟨⟨x, hx, rfl⟩, hnb⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    have hst : nrd (star x) = nrd x := by simp [nrd]
    change nrd (star x) = nrdScale11 true false * (m : ℚ) at hnb
    rw [hst] at hnb; simpa [nrdScale11] using hnb
  · simpa [bimod11, nrdScale11] using hfin_O2 m

/-- Orthogonal splitting of the shell `{b ∈ bimod11 i₁ i₂ | nrd b = nrdScale11 * m}` for `m > 0`
into Boundary 1 (`c₂ = 0`), Boundary 2 (`c₁ = 0`), and the interior gluing sum. -/
private lemma bimod11_ncard_eq_boundary_add_interior {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {i₁ i₂ : Bool} {φ₁ : Emb11 D i₁} {φ₂ : Emb11 D i₂}
    (hx₁ : (⟦⟨i₁, φ₁⟩⟧ : X11 D) ∈ X11Pos hD_neg hD_fund hχ11)
    (hx₂ : (⟦⟨i₂, φ₂⟩⟧ : X11 D) ∈ X11Pos hD_neg hD_fund hχ11)
    {m : ℕ} (hm : 0 < m) :
    {b ∈ (bimod11 i₁ i₂ : Set B11) | nrd b = nrdScale11 i₁ i₂ * (m : ℚ)}.ncard =
      {b ∈ (bimod11 i₁ i₂ : Set B11) |
        φ₁.1 ⟨0, 1⟩ * b = b * φ₂.1 ⟨0, 1⟩ ∧ nrd b = nrdScale11 i₁ i₂ * (m : ℚ)}.ncard +
      {b ∈ (bimod11 i₁ i₂ : Set B11) |
        φ₁.1 ⟨0, 1⟩ * b = -b * φ₂.1 ⟨0, 1⟩ ∧ nrd b = nrdScale11 i₁ i₂ * (m : ℚ)}.ncard +
      ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ 11 ∣ m * D.natAbs - n₁),
        (GluingSet11 φ₁ φ₂ n₁ ((m * D.natAbs - n₁) / 11)).ncard := by
  classical
  set δ₁ := φ₁.1 ⟨0, 1⟩
  set δ₂ := φ₂.1 ⟨0, 1⟩
  set ω₁ := φ₁.1 (omegaD D)
  set ω₂ := φ₂.1 (omegaD D)
  have h2ω₁ : (2 : ℚ) • ω₁ - ((D : ℚ) : B11) = δ₁ := by
    have := congrArg φ₁.1 (two_smul_omegaD_sub_D (D := D))
    rw [map_sub, map_smul] at this
    have hD_map : φ₁.1 ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) = ((D : ℚ) : B11) := by
      change φ₁.1 (algebraMap ℚ _ (D : ℚ)) = ((D : ℚ) : B11)
      rw [AlgHom.commutes]; ext <;> simp
    rwa [hD_map] at this
  have h2ω₂ : (2 : ℚ) • ω₂ - ((D : ℚ) : B11) = δ₂ := by
    have := congrArg φ₂.1 (two_smul_omegaD_sub_D (D := D))
    rw [map_sub, map_smul] at this
    have hD_map : φ₂.1 ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) = ((D : ℚ) : B11) := by
      change φ₂.1 (algebraMap ℚ _ (D : ℚ)) = ((D : ℚ) : B11)
      rw [AlgHom.commutes]; ext <;> simp
    rwa [hD_map] at this
  have hδ₁_sq : δ₁ * δ₁ = ((D : ℚ) : B11) := phi_delta_sq φ₁.1
  have hδ₂_sq : δ₂ * δ₂ = ((D : ℚ) : B11) := phi_delta_sq φ₂.1
  have hnrd_δ₁ : nrd δ₁ = (D.natAbs : ℚ) := by
    rw [nrd_algHom_B11 hD_neg φ₁.1 ⟨0, 1⟩]; simp
    have : (-D : ℤ) = (D.natAbs : ℤ) := (Int.ofNat_natAbs_of_nonpos hD_neg.le).symm
    exact_mod_cast this
  have hnrd_δ₂ : nrd δ₂ = (D.natAbs : ℚ) := by
    rw [nrd_algHom_B11 hD_neg φ₂.1 ⟨0, 1⟩]; simp
    have : (-D : ℤ) = (D.natAbs : ℤ) := (Int.ofNat_natAbs_of_nonpos hD_neg.le).symm
    exact_mod_cast this
  let c1 : B11 → B11 := fun b ↦ ω₁ * b + b * ω₂ - (D : ℚ) • b
  let c2 : B11 → B11 := fun b ↦ (ω₁ * b - b * ω₂) * invB11 j11
  have hc1_eq : ∀ b : B11, (2 : ℚ) • c1 b = δ₁ * b + b * δ₂ := fun b ↦ by
    dsimp only [c1]
    have hD_mul : ∀ x : B11, ((D : ℚ) : B11) * x = (D : ℚ) • x := fun x ↦ by ext <;> simp
    have hmul_D : ∀ x : B11, x * ((D : ℚ) : B11) = (D : ℚ) • x := fun x ↦ by ext <;> simp <;> ring
    rw [← h2ω₁, ← h2ω₂, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hD_mul, hmul_D]
    ext <;> simp <;> ring
  have hc2j_eq : ∀ b : B11, (2 : ℚ) • (c2 b * j11) = δ₁ * b - b * δ₂ := fun b ↦ by
    dsimp only [c2]
    rw [mul_assoc, invB11_mul j11_ne_zero, mul_one]
    have hD_mul : ∀ x : B11, ((D : ℚ) : B11) * x = (D : ℚ) • x := fun x ↦ by ext <;> simp
    have hmul_D : ∀ x : B11, x * ((D : ℚ) : B11) = (D : ℚ) • x := fun x ↦ by ext <;> simp <;> ring
    rw [← h2ω₁, ← h2ω₂, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hD_mul, hmul_D]
    ext <;> simp <;> ring
  have hsum_c : ∀ b : B11, c1 b + c2 b * j11 = δ₁ * b := fun b ↦ by
    have h1 := congrArg ((1 / 2 : ℚ) • ·) (congrArg₂ (· + ·) (hc1_eq b) (hc2j_eq b))
    rw [← smul_add, smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul] at h1
    have h2 : (1 / 2 : ℚ) • ((δ₁ * b + b * δ₂) + (δ₁ * b - b * δ₂)) = δ₁ * b := by
      ext <;> simp <;> ring
    rw [h1, h2]
  have hsub_c : ∀ b : B11, c1 b - c2 b * j11 = b * δ₂ := fun b ↦ by
    have h1 := congrArg ((1 / 2 : ℚ) • ·) (congrArg₂ (· - ·) (hc1_eq b) (hc2j_eq b))
    rw [← smul_sub, smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul] at h1
    have h2 : (1 / 2 : ℚ) • ((δ₁ * b + b * δ₂) - (δ₁ * b - b * δ₂)) = b * δ₂ := by
      ext <;> simp <;> ring
    rw [h1, h2]
  have hnrd_split : ∀ b : B11, nrd (c1 b) + 11 * nrd (c2 b) = (D.natAbs : ℚ) * nrd b := fun b ↦ by
    have hpara : ∀ x y : B11, nrd (x + y) + nrd (x - y) = 2 * (nrd x + nrd y) := fun x y ↦ by
      simp [nrd]; ring
    have h1 := hpara (c1 b) (c2 b * j11)
    rw [hsum_c b, hsub_c b, nrd_mul_B11, nrd_mul_B11, hnrd_δ₁, hnrd_δ₂,
      nrd_mul_B11, nrd_j11] at h1
    linarith
  have hc1_comm : ∀ b : B11, δ₁ * c1 b = c1 b * δ₂ := fun b ↦ by
    have h2 : (2 : ℚ) • (δ₁ * c1 b) = (2 : ℚ) • (c1 b * δ₂) := by
      rw [← Algebra.mul_smul_comm, ← Algebra.smul_mul_assoc, hc1_eq b, mul_add, add_mul,
        ← mul_assoc, hδ₁_sq, mul_assoc b, hδ₂_sq, mul_assoc]
      have hD_comm : ((D : ℚ) : B11) * b = b * ((D : ℚ) : B11) := by ext <;> simp <;> ring
      rw [hD_comm, add_comm]
    have h3 := congrArg ((1 / 2 : ℚ) • ·) h2
    simpa [smul_smul] using h3
  have hc2j_anti : ∀ b : B11, δ₁ * (c2 b * j11) = -(c2 b * j11) * δ₂ := fun b ↦ by
    have h2 : (2 : ℚ) • (δ₁ * (c2 b * j11)) = (2 : ℚ) • (-(c2 b * j11) * δ₂) := by
      rw [← Algebra.mul_smul_comm, hc2j_eq b, neg_mul, smul_neg, ← Algebra.smul_mul_assoc, hc2j_eq b,
        mul_sub, sub_mul, ← mul_assoc, hδ₁_sq, mul_assoc b, hδ₂_sq, mul_assoc]
      have hD_comm : ((D : ℚ) : B11) * b = b * ((D : ℚ) : B11) := by ext <;> simp <;> ring
      rw [hD_comm]; abel
    have h3 := congrArg ((1 / 2 : ℚ) • ·) h2
    simpa [smul_smul] using h3
  -- Partition `S := {b ∈ bimod11 i₁ i₂ | nrd b = nrdScale11 * m}` into `B1`, `B2`, and `IntSet n₁`.
  set S : Set B11 := {b ∈ (bimod11 i₁ i₂ : Set B11) | nrd b = nrdScale11 i₁ i₂ * (m : ℚ)}
  set B1 : Set B11 := {b ∈ (bimod11 i₁ i₂ : Set B11) | δ₁ * b = b * δ₂ ∧ nrd b = nrdScale11 i₁ i₂ * (m : ℚ)}
  set B2 : Set B11 := {b ∈ (bimod11 i₁ i₂ : Set B11) | δ₁ * b = -b * δ₂ ∧ nrd b = nrdScale11 i₁ i₂ * (m : ℚ)}
  set idxSet : Finset ℕ := (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ 11 ∣ m * D.natAbs - n₁)
  let IntSet : ℕ → Set B11 := fun n₁ ↦
    {b ∈ S | nrd (c1 b) = nrdScale11 i₁ i₂ * (n₁ : ℚ)}
  have hfin_S : S.Finite := bimod11_shell_finite i₁ i₂ m
  have hB1_sub : B1 ⊆ S := fun b ⟨hb, _, hnb⟩ ↦ ⟨hb, hnb⟩
  have hB2_sub : B2 ⊆ S := fun b ⟨hb, _, hnb⟩ ↦ ⟨hb, hnb⟩
  have hB1_iff : ∀ b ∈ S, b ∈ B1 ↔ c2 b = 0 := fun b hb ↦ by
    constructor
    · rintro ⟨_, hcomm, _⟩
      have h1 : (2 : ℚ) • (c2 b * j11) = 0 := by rw [hc2j_eq b, hcomm, sub_self]
      have h2 : c2 b * j11 = 0 := by
        have := congrArg ((1 / 2 : ℚ) • ·) h1; simpa [smul_smul] using this
      have h3 := congrArg (· * invB11 j11) h2
      rwa [mul_assoc, mul_invB11 j11_ne_zero, mul_one, zero_mul] at h3
    · intro h0
      refine ⟨hb.1, ?_, hb.2⟩
      have h1 := hc2j_eq b
      rw [h0, zero_mul, smul_zero] at h1
      exact sub_eq_zero.mp h1.symm
  have hB2_iff : ∀ b ∈ S, b ∈ B2 ↔ c1 b = 0 := fun b hb ↦ by
    constructor
    · rintro ⟨_, hanti, _⟩
      have h1 : (2 : ℚ) • c1 b = 0 := by rw [hc1_eq b, hanti, neg_mul, neg_add_cancel]
      have := congrArg ((1 / 2 : ℚ) • ·) h1; simpa [smul_smul] using this
    · intro h0
      refine ⟨hb.1, ?_, hb.2⟩
      have h1 := hc1_eq b
      rw [h0, smul_zero] at h1
      rw [neg_mul]; exact eq_neg_of_add_eq_zero_left h1.symm
  have hdisj_B12 : Disjoint B1 B2 := by
    rw [Set.disjoint_left]
    rintro b hb1 hb2
    have h1 := (hB1_iff b (hB1_sub hb1)).mp hb1
    have h2 := (hB2_iff b (hB2_sub hb2)).mp hb2
    have hn := hnrd_split b
    rw [h1, h2, show nrd (0 : B11) = 0 by simp [nrd], mul_zero, add_zero, hb1.2.2] at hn
    have hsc_pos : (0 : ℚ) < nrdScale11 i₁ i₂ := by dsimp only [nrdScale11]; split_ifs <;> norm_num
    have hD_pos : (0 : ℚ) < (D.natAbs : ℚ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hD_neg.ne)
    have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
    nlinarith [mul_pos hD_pos (mul_pos hsc_pos hm_pos)]
  have hS_union : S = B1 ∪ B2 ∪ (⋃ n₁ ∈ (idxSet : Set ℕ), IntSet n₁) := by
    ext b; constructor
    · intro hb
      by_cases h1 : c2 b = 0
      · exact Or.inl (Or.inl ((hB1_iff b hb).mpr h1))
      · by_cases h2 : c1 b = 0
        · exact Or.inl (Or.inr ((hB2_iff b hb).mpr h2))
        · right
          have hc1_mem : c1 b ∈ bimod11 i₁ i₂ := by
            have hD_z : (D : ℚ) • b = (D : ℤ) • b := by
              rw [← Int.cast_smul_eq_zsmul ℚ D]
            dsimp only [c1]; rw [hD_z]
            exact (bimod11 i₁ i₂).sub_mem
              ((bimod11 i₁ i₂).add_mem (O11_mul_bimod11 i₁ i₂ φ₁.2 hb.1)
                (bimod11_mul_O11 i₁ i₂ hb.1 φ₂.2))
              ((bimod11 i₁ i₂).zsmul_mem hb.1 D)
          have hc2_mem : c2 b ∈ bimod11 i₁ i₂ :=
            antiIntertwine_mul_invB11_j11_mem_bimod11 hD_neg hD_fund hχ11 hx₁ hx₂ hb.1
          obtain ⟨k1, hk1⟩ := nrd_bimod11_int i₁ i₂ hc1_mem
          obtain ⟨k2, hk2⟩ := nrd_bimod11_int i₁ i₂ hc2_mem
          have hsc_pos : (0 : ℚ) < nrdScale11 i₁ i₂ := by dsimp only [nrdScale11]; split_ifs <;> norm_num
          have hk1_pos : 0 < k1 := by
            have := nrd_pos_B11 h2; rw [hk1] at this
            have : (0 : ℚ) < (k1 : ℚ) := by nlinarith
            exact_mod_cast this
          have hk2_pos : 0 < k2 := by
            have := nrd_pos_B11 h1; rw [hk2] at this
            have : (0 : ℚ) < (k2 : ℚ) := by nlinarith
            exact_mod_cast this
          have hsum_k : k1 + 11 * k2 = (m : ℤ) * (D.natAbs : ℤ) := by
            have hn := hnrd_split b
            rw [hk1, hk2, hb.2] at hn
            have hq : (k1 : ℚ) + 11 * (k2 : ℚ) = (m : ℚ) * (D.natAbs : ℚ) := by
              apply mul_left_cancel₀ hsc_pos.ne'
              linear_combination hn
            have hq' : ((k1 + 11 * k2 : ℤ) : ℚ) = (((m : ℤ) * (D.natAbs : ℤ) : ℤ) : ℚ) := by
              rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_mul, Int.cast_natCast,
                Int.cast_natCast]
              exact hq
            exact_mod_cast hq'
          set n₁ : ℕ := k1.toNat
          have hn₁_eq : (n₁ : ℤ) = k1 := Int.toNat_of_nonneg hk1_pos.le
          have hn₁_mem : n₁ ∈ idxSet := by
            simp only [idxSet, Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨by omega, by omega⟩, ⟨k2.toNat, by omega⟩⟩
          rw [Set.mem_iUnion₂]
          exact ⟨n₁, hn₁_mem, hb, by rw [hk1, ← hn₁_eq, Int.cast_natCast]⟩
    · rintro ((hb1 | hb2) | hbi)
      · exact hB1_sub hb1
      · exact hB2_sub hb2
      · rw [Set.mem_iUnion₂] at hbi
        rcases hbi with ⟨_, _, hb, _⟩; exact hb
  have hdisj_B_Int : Disjoint (B1 ∪ B2) (⋃ n₁ ∈ (idxSet : Set ℕ), IntSet n₁) := by
    rw [Set.disjoint_left]
    rintro b (hb1 | hb2) hbi
    · rw [Set.mem_iUnion₂] at hbi
      rcases hbi with ⟨n₁, hn₁, _, hnc1⟩
      simp only [Finset.mem_coe, idxSet, Finset.mem_filter, Finset.mem_Icc] at hn₁
      have h0 := (hB1_iff b (hB1_sub hb1)).mp hb1
      have hn := hnrd_split b
      rw [h0, show nrd (0 : B11) = 0 by simp [nrd], mul_zero, add_zero, hnc1, hb1.2.2] at hn
      have hsc_pos : (0 : ℚ) < nrdScale11 i₁ i₂ := by dsimp only [nrdScale11]; split_ifs <;> norm_num
      have hq : (n₁ : ℚ) = (m * D.natAbs : ℕ) := by
        push_cast; apply mul_left_cancel₀ hsc_pos.ne'; linear_combination hn
      have : n₁ = m * D.natAbs := by exact_mod_cast hq
      have hD_pos : 0 < D.natAbs := Int.natAbs_pos.mpr hD_neg.ne
      have : 0 < m * D.natAbs := Nat.mul_pos hm hD_pos
      omega
    · rw [Set.mem_iUnion₂] at hbi
      rcases hbi with ⟨n₁, hn₁, _, hnc1⟩
      simp only [Finset.mem_coe, idxSet, Finset.mem_filter, Finset.mem_Icc] at hn₁
      have h0 := (hB2_iff b (hB2_sub hb2)).mp hb2
      rw [h0, show nrd (0 : B11) = 0 by simp [nrd]] at hnc1
      have hsc_pos : (0 : ℚ) < nrdScale11 i₁ i₂ := by dsimp only [nrdScale11]; split_ifs <;> norm_num
      have : (n₁ : ℚ) = 0 := by nlinarith
      have : n₁ = 0 := by exact_mod_cast this
      omega
  have hdisj_Int : Set.PairwiseDisjoint (idxSet : Set ℕ) IntSet := by
    intro n₁ _ n₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro b ⟨_, h1⟩ ⟨_, h2⟩
    have hsc_pos : (0 : ℚ) < nrdScale11 i₁ i₂ := by dsimp only [nrdScale11]; split_ifs <;> norm_num
    have : (n₁ : ℚ) = (n₂ : ℚ) := mul_left_cancel₀ hsc_pos.ne' (h1.symm.trans h2)
    exact hne (by exact_mod_cast this)
  -- Each `IntSet n₁` is in bijection with `GluingSet11 φ₁ φ₂ n₁ ((m * D.natAbs - n₁) / 11)`.
  have hInt_eq : ∀ n₁ ∈ idxSet,
      (IntSet n₁).ncard = (GluingSet11 φ₁ φ₂ n₁ ((m * D.natAbs - n₁) / 11)).ncard := by
    intro n₁ hn₁
    simp only [idxSet, Finset.mem_filter, Finset.mem_Icc] at hn₁
    set n₂ := (m * D.natAbs - n₁) / 11
    have hn12 : n₁ + 11 * n₂ = m * D.natAbs := by
      have := Nat.mul_div_cancel' hn₁.2; omega
    refine Set.ncard_congr (fun b _ ↦ (c1 b, c2 b)) ?_ ?_ ?_
    · rintro b ⟨hb, hnc1⟩
      have hc1_mem : c1 b ∈ bimod11 i₁ i₂ := by
        have hD_z : (D : ℚ) • b = (D : ℤ) • b := by rw [← Int.cast_smul_eq_zsmul ℚ D]
        dsimp only [c1]; rw [hD_z]
        exact (bimod11 i₁ i₂).sub_mem
          ((bimod11 i₁ i₂).add_mem (O11_mul_bimod11 i₁ i₂ φ₁.2 hb.1)
            (bimod11_mul_O11 i₁ i₂ hb.1 φ₂.2))
          ((bimod11 i₁ i₂).zsmul_mem hb.1 D)
      have hc2_mem : c2 b ∈ bimod11 i₁ i₂ :=
        antiIntertwine_mul_invB11_j11_mem_bimod11 hD_neg hD_fund hχ11 hx₁ hx₂ hb.1
      have hnc2 : nrd (c2 b) = nrdScale11 i₁ i₂ * (n₂ : ℚ) := by
        have hn := hnrd_split b
        rw [hnc1, hb.2] at hn
        have hn12q : (n₁ : ℚ) + 11 * (n₂ : ℚ) = (m : ℚ) * (D.natAbs : ℚ) := by exact_mod_cast hn12
        linarith [show (D.natAbs : ℚ) * (nrdScale11 i₁ i₂ * (m : ℚ)) =
          nrdScale11 i₁ i₂ * ((n₁ : ℚ) + 11 * (n₂ : ℚ)) by rw [hn12q]; ring]
      exact ⟨hc1_mem, hc2_mem, hc1_comm b, hc2j_anti b, hnc1, hnc2, b, hb.1, (hsum_c b).symm⟩
    · intro b₁ b₂ _ _ heq
      have hf : c1 b₁ = c1 b₂ := congrArg Prod.fst heq
      have hs : c2 b₁ = c2 b₂ := congrArg Prod.snd heq
      have h1 : δ₁ * b₁ = δ₁ * b₂ := by
        rw [← hsum_c b₁, ← hsum_c b₂, hf, hs]
      have h2 := congrArg (δ₁ * ·) h1
      rw [← mul_assoc, ← mul_assoc, hδ₁_sq] at h2
      have hD_ne : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_neg.ne
      have h3 := congrArg ((D : ℚ)⁻¹ • ·) h2
      have hD_mul : ∀ x : B11, ((D : ℚ) : B11) * x = (D : ℚ) • x := fun x ↦ by ext <;> simp
      rw [hD_mul, hD_mul, smul_smul, smul_smul, inv_mul_cancel₀ hD_ne, one_smul, one_smul] at h3
      exact h3
    · rintro ⟨p1, p2⟩ ⟨hp1_mem, hp2_mem, hp1_comm, hp2_anti, hnp1, hnp2, b, hb_bim, hglue⟩
      have hp1_eq : c1 b = p1 := by
        have h1 : (2 : ℚ) • c1 b = (2 : ℚ) • p1 := by
          rw [hc1_eq b, hglue]
          have hbδ₂ : b * δ₂ = p1 - p2 * j11 := by
            have h4 : δ₁ * (p1 - p2 * j11) = (p1 + p2 * j11) * δ₂ := by
              rw [mul_sub, add_mul, hp1_comm, hp2_anti, neg_mul, sub_neg_eq_add]
            have h5 : δ₁ * (b * δ₂) = δ₁ * (p1 - p2 * j11) := by
              rw [← mul_assoc, hglue, h4]
            have h6 := congrArg (δ₁ * ·) h5
            rw [← mul_assoc δ₁ δ₁, ← mul_assoc δ₁ δ₁, hδ₁_sq] at h6
            have hD_ne : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_neg.ne
            have hD_mul : ∀ x : B11, ((D : ℚ) : B11) * x = (D : ℚ) • x := fun x ↦ by ext <;> simp
            have h7 := congrArg ((D : ℚ)⁻¹ • ·) h6
            rw [hD_mul, hD_mul, smul_smul, smul_smul, inv_mul_cancel₀ hD_ne, one_smul, one_smul] at h7
            exact h7
          rw [hbδ₂]; ext <;> simp <;> ring
        have := congrArg ((1 / 2 : ℚ) • ·) h1; simpa [smul_smul] using this
      have hp2_eq : c2 b = p2 := by
        have h1 : c2 b * j11 = p2 * j11 := by
          have := hsum_c b; rw [hp1_eq, hglue] at this; exact add_left_cancel this
        have h2 := congrArg (· * invB11 j11) h1
        rw [mul_assoc (c2 b), mul_assoc p2, mul_invB11 j11_ne_zero, mul_one, mul_one] at h2
        exact h2
      have hnb : nrd b = nrdScale11 i₁ i₂ * (m : ℚ) := by
        have hn := hnrd_split b
        rw [hp1_eq, hp2_eq, hnp1, hnp2] at hn
        have hn12q : (n₁ : ℚ) + 11 * (n₂ : ℚ) = (m : ℚ) * (D.natAbs : ℚ) := by exact_mod_cast hn12
        have hD_pos : (0 : ℚ) < (D.natAbs : ℚ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hD_neg.ne)
        apply mul_left_cancel₀ hD_pos.ne'
        rw [← hn]
        linear_combination nrdScale11 i₁ i₂ * hn12q
      exact ⟨b, ⟨⟨hb_bim, hnb⟩, hp1_eq.symm ▸ hnp1⟩, Prod.ext hp1_eq hp2_eq⟩
  -- Combine the `ncard` of the disjoint union.
  have hfin_Int : ∀ n₁ ∈ idxSet, (IntSet n₁).Finite := fun n₁ _ ↦ hfin_S.subset fun _ h ↦ h.1
  have hbi : ∀ s : Finset ℕ, Set.PairwiseDisjoint (s : Set ℕ) IntSet →
      (∀ n₁ ∈ s, (IntSet n₁).Finite) →
      (⋃ n₁ ∈ (s : Set ℕ), IntSet n₁).ncard = ∑ n₁ ∈ s, (IntSet n₁).ncard := by
    intro s
    induction s using Finset.induction with
    | empty => intros; simp
    | @insert a s ha ih =>
      intro hd hf
      rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha,
        Set.ncard_union_eq
          (by rw [Set.disjoint_iUnion₂_right]; intro x hx; exact hd (Finset.mem_insert_self a s)
                (Finset.mem_insert_of_mem hx) (fun h ↦ ha (h ▸ hx)))
          (hf a (Finset.mem_insert_self a s))
          (s.finite_toSet.biUnion fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)),
        ih (hd.subset (Finset.subset_insert a s)) (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))]
  change S.ncard = B1.ncard + B2.ncard + _
  rw [hS_union,
    Set.ncard_union_eq hdisj_B_Int ((hfin_S.subset hB1_sub).union (hfin_S.subset hB2_sub))
      (idxSet.finite_toSet.biUnion hfin_Int),
    Set.ncard_union_eq hdisj_B12 (hfin_S.subset hB1_sub) (hfin_S.subset hB2_sub),
    hbi idxSet hdisj_Int hfin_Int,
    Finset.sum_congr rfl hInt_eq]

/-- Boundary 1 sum (`c₂ = 0`): equals `2 * thetaKConstTerm * rK m`. -/
private lemma sum_boundary_n2_zero_11 {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {m : ℕ} (hm : 0 < m) :
    letI : Finite (X11Pos hD_neg hD_fund hχ11) := finite_X11Pos hD_neg hD_fund hχ11
    letI : Fintype (X11Pos hD_neg hD_fund hχ11) := Fintype.ofFinite _
    (2 / (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ) ^ 2) *
      ∑ x₁ : X11Pos hD_neg hD_fund hχ11, ∑ x₂ : X11Pos hD_neg hD_fund hχ11,
        ({b ∈ (bimod11 x₁.1.out.1 x₂.1.out.1 : Set B11) |
          x₁.1.out.2.1 ⟨0, 1⟩ * b = b * x₂.1.out.2.1 ⟨0, 1⟩ ∧
          nrd b = nrdScale11 x₁.1.out.1 x₂.1.out.1 * (m : ℚ)}.ncard : ℂ) =
      2 * GrossTraceLocal.thetaKConstTerm hD_fund * RankinSelbergOne.rK hD_fund m := by
  classical
  let : Finite (X11Pos hD_neg hD_fund hχ11) := finite_X11Pos hD_neg hD_fund hχ11
  let : Fintype (X11Pos hD_neg hD_fund hχ11) := Fintype.ofFinite _
  let e := clK_equiv_X11Pos hD_neg hD_fund hχ11
  rw [← Equiv.sum_comp e]
  simp_rw [← Equiv.sum_comp e]
  have hterm : ∀ A B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
      ({b ∈ (bimod11 (e A).1.out.1 (e B).1.out.1 : Set B11) |
        (e A).1.out.2.1 ⟨0, 1⟩ * b = b * (e B).1.out.2.1 ⟨0, 1⟩ ∧
        nrd b = nrdScale11 (e A).1.out.1 (e B).1.out.1 * (m : ℚ)}.ncard : ℂ) =
      (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ) *
        (GrossGenus.idealClassCount (B⁻¹ * A) m : ℂ) := by
    intro A B
    have hC : clKAct11 hD_neg hD_fund (A⁻¹ * B) (⟦(e A).1.out⟧ : X11 D) = ⟦(e B).1.out⟧ := by
      rw [Quotient.out_eq, Quotient.out_eq]
      change clKAct11 hD_neg hD_fund (A⁻¹ * B) (clKAct11 hD_neg hD_fund A (baseX11 hD_neg hD_fund hχ11)) =
        clKAct11 hD_neg hD_fund B (baseX11 hD_neg hD_fund hχ11)
      rw [← clKAct11_mul, mul_inv_cancel_left]
    have hcard := card_intertwining_11_eq hD_neg hD_fund (A⁻¹ * B) hC hm
    rw [mul_inv_rev, inv_inv] at hcard
    exact_mod_cast hcard
  simp_rw [hterm, ← Finset.mul_sum]
  have hinner : ∀ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
      ∑ B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
        (GrossGenus.idealClassCount (B⁻¹ * A) m : ℂ) =
      RankinSelbergOne.rK hD_fund m := by
    intro A
    let eqv : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ≃
        ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :=
      (Equiv.inv _).trans (Equiv.mulRight A)
    have h1 := Equiv.sum_comp eqv (fun C ↦ (GrossGenus.idealClassCount C m : ℂ))
    change ∑ B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
      (GrossGenus.idealClassCount (eqv B) m : ℂ) = _
    rw [h1]
    exact sum_idealClassCount_eq_rK hD_neg hD_fund hm
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have htheta : GrossTraceLocal.thetaKConstTerm hD_fund =
      (Fintype.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : ℂ) /
        (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ) := by
    rw [GrossTraceLocal.thetaKConstTerm]
    exact (GrossGenus.classNumber_div_card_units_eq_rK_zero hD_neg hD_fund).symm
  rw [htheta]
  have hw_pos : 0 < Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ := by
    have := GrossGenus.card_units_O_D hD_neg hD_fund; split_ifs at this <;> omega
  have hw_ne : (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hw_pos.ne'
  field_simp [hw_ne]

/-- Boundary 2 sum (`c₁ = 0`): equals `if 11 ∣ m then 2 * thetaKConstTerm * rK (m / 11) else 0`. -/
private lemma sum_boundary_n1_zero_11 {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {m : ℕ} (hm : 0 < m) :
    letI : Finite (X11Pos hD_neg hD_fund hχ11) := finite_X11Pos hD_neg hD_fund hχ11
    letI : Fintype (X11Pos hD_neg hD_fund hχ11) := Fintype.ofFinite _
    (2 / (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ) ^ 2) *
      ∑ x₁ : X11Pos hD_neg hD_fund hχ11, ∑ x₂ : X11Pos hD_neg hD_fund hχ11,
        ({b ∈ (bimod11 x₁.1.out.1 x₂.1.out.1 : Set B11) |
          x₁.1.out.2.1 ⟨0, 1⟩ * b = -b * x₂.1.out.2.1 ⟨0, 1⟩ ∧
          nrd b = nrdScale11 x₁.1.out.1 x₂.1.out.1 * (m : ℚ)}.ncard : ℂ) =
      if 11 ∣ m then
        2 * GrossTraceLocal.thetaKConstTerm hD_fund * RankinSelbergOne.rK hD_fund (m / 11)
      else 0 := by
  classical
  let : Finite (X11Pos hD_neg hD_fund hχ11) := finite_X11Pos hD_neg hD_fund hχ11
  let : Fintype (X11Pos hD_neg hD_fund hχ11) := Fintype.ofFinite _
  -- For each `(x₁, x₂)` and `b` with `δ₁ * b = -b * δ₂`, `b * invB11 j11 ∈ bimod11`!
  have hb_div11 : ∀ (x₁ x₂ : X11Pos hD_neg hD_fund hχ11) (b : B11),
      b ∈ bimod11 x₁.1.out.1 x₂.1.out.1 →
      x₁.1.out.2.1 ⟨0, 1⟩ * b = -b * x₂.1.out.2.1 ⟨0, 1⟩ →
      b * invB11 j11 ∈ bimod11 x₁.1.out.1 x₂.1.out.1 := by
    intro x₁ x₂ b hb hanti
    have hanti_j := antiIntertwine_mul_invB11_j11_mem_bimod11 hD_neg hD_fund hχ11
      (by rw [Quotient.out_eq]; exact x₁.2) (by rw [Quotient.out_eq]; exact x₂.2) hb
    have h1 : x₁.1.out.2.1 (omegaD D) * b - b * x₂.1.out.2.1 (omegaD D) = x₁.1.out.2.1 ⟨0, 1⟩ * b := by
      have h2ω₁ : (2 : ℚ) • x₁.1.out.2.1 (omegaD D) - ((D : ℚ) : B11) = x₁.1.out.2.1 ⟨0, 1⟩ := by
        have := congrArg x₁.1.out.2.1 (two_smul_omegaD_sub_D (D := D))
        rw [map_sub, map_smul] at this
        have hD_map : x₁.1.out.2.1 ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) = ((D : ℚ) : B11) := by
          change x₁.1.out.2.1 (algebraMap ℚ _ (D : ℚ)) = ((D : ℚ) : B11)
          rw [AlgHom.commutes]; ext <;> simp
        rwa [hD_map] at this
      have h2ω₂ : (2 : ℚ) • x₂.1.out.2.1 (omegaD D) - ((D : ℚ) : B11) = x₂.1.out.2.1 ⟨0, 1⟩ := by
        have := congrArg x₂.1.out.2.1 (two_smul_omegaD_sub_D (D := D))
        rw [map_sub, map_smul] at this
        have hD_map : x₂.1.out.2.1 ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) = ((D : ℚ) : B11) := by
          change x₂.1.out.2.1 (algebraMap ℚ _ (D : ℚ)) = ((D : ℚ) : B11)
          rw [AlgHom.commutes]; ext <;> simp
        rwa [hD_map] at this
      have hD_mul : ∀ x : B11, ((D : ℚ) : B11) * x = (D : ℚ) • x := fun x ↦ by ext <;> simp
      have hmul_D : ∀ x : B11, x * ((D : ℚ) : B11) = (D : ℚ) • x := fun x ↦ by ext <;> simp <;> ring
      have h2 : (2 : ℚ) • (x₁.1.out.2.1 (omegaD D) * b - b * x₂.1.out.2.1 (omegaD D)) =
          (2 : ℚ) • (x₁.1.out.2.1 ⟨0, 1⟩ * b) := by
        rw [smul_sub, ← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm]
        have h3 : (2 : ℚ) • x₁.1.out.2.1 (omegaD D) * b - b * (2 : ℚ) • x₂.1.out.2.1 (omegaD D) =
            x₁.1.out.2.1 ⟨0, 1⟩ * b - b * x₂.1.out.2.1 ⟨0, 1⟩ := by
          rw [← h2ω₁, ← h2ω₂, sub_mul, mul_sub, hD_mul, hmul_D]; ext <;> simp
        rw [h3, show b * x₂.1.out.2.1 ⟨0, 1⟩ = -(x₁.1.out.2.1 ⟨0, 1⟩ * b) by rw [hanti]; simp]
        ext <;> simp <;> ring
      have h3 := congrArg ((1 / 2 : ℚ) • ·) h2; simpa [smul_smul] using h3
    rw [h1] at hanti_j
    -- Now `nrd (δ₁ * b * invB11 j11) = (-D) * nrd b / 11` is in `nrdScale11 * ℤ`, and `11 ∤ D`!
    obtain ⟨k, hk⟩ := nrd_bimod11_int x₁.1.out.1 x₂.1.out.1 hb
    obtain ⟨k', hk'⟩ := nrd_bimod11_int x₁.1.out.1 x₂.1.out.1 hanti_j
    have hD_not11 : ¬ (11 : ℤ) ∣ D := by
      intro hdvd
      have h0 : (D : ZMod 11) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd D 11).mpr hdvd
      exact not_isSquare_zmod11_of_chiD_neg_one hD_fund hχ11 (h0 ▸ ⟨0, by simp⟩)
    have hnrd_δ₁ : nrd (x₁.1.out.2.1 ⟨0, 1⟩) = -(D : ℚ) := by
      rw [nrd_algHom_B11 hD_neg x₁.1.out.2.1 ⟨0, 1⟩]; simp
    have h11_Dk : (-D) * k = 11 * k' := by
      have hsc_pos : (0 : ℚ) < nrdScale11 x₁.1.out.1 x₂.1.out.1 := by
        dsimp only [nrdScale11]; split_ifs <;> norm_num
      have hq : nrd (x₁.1.out.2.1 ⟨0, 1⟩ * b * invB11 j11) =
          (-(D : ℚ)) * (nrdScale11 x₁.1.out.1 x₂.1.out.1 * (k : ℚ)) / 11 := by
        rw [nrd_mul_B11, nrd_mul_B11, hnrd_δ₁, hk, invB11_j11_eq,
          show nrd ((-1 / 11 : ℚ) • j11) = 1 / 11 by simp [nrd, j11]; norm_num]; ring
      rw [hk'] at hq
      have hq2 : (((-D) * k : ℤ) : ℚ) = ((11 * k' : ℤ) : ℚ) := by
        push_cast; apply mul_left_cancel₀ hsc_pos.ne'; linarith
      exact_mod_cast hq2
    have h11_k : (11 : ℤ) ∣ k := by
      have hp11 : Prime (11 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 11)
      rcases hp11.dvd_mul.mp ⟨k', h11_Dk⟩ with h | h
      · exact absurd (dvd_neg.mp h) hD_not11
      · exact h
    exact mul_invB11_j11_mem_bimod11_of_dvd x₁.1.out.1 x₂.1.out.1 hb hk h11_k
  split_ifs with h11m
  · -- `11 ∣ m`: `b ↦ b * invB11 j11` maps onto intertwiners for `(x₁, tau11 (conjX11 x₂))` of norm `m / 11`!
    have hm11_pos : 0 < m / 11 := Nat.div_pos (Nat.le_of_dvd hm h11m) (by norm_num)
    let e := clK_equiv_X11Pos hD_neg hD_fund hχ11
    rw [← Equiv.sum_comp e]
    simp_rw [← Equiv.sum_comp e]
    have hterm : ∀ A B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
        ({b ∈ (bimod11 (e A).1.out.1 (e B).1.out.1 : Set B11) |
          (e A).1.out.2.1 ⟨0, 1⟩ * b = -b * (e B).1.out.2.1 ⟨0, 1⟩ ∧
          nrd b = nrdScale11 (e A).1.out.1 (e B).1.out.1 * (m : ℚ)}.ncard : ℂ) =
        (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ) *
          (GrossGenus.idealClassCount ((CW11 hD_neg hD_fund hχ11 * B⁻¹)⁻¹ * A) (m / 11) : ℂ) := by
      intro A B
      set x₁ := e A
      set x₂ := e B
      set i₁ := x₁.1.out.1
      set i₂ := x₂.1.out.1
      set φ₁ := x₁.1.out.2
      set φ₂ := x₂.1.out.2
      let φ₂' : Emb11 D i₂ := ⟨j11Conj.toAlgHom.comp (φ₂.1.comp (conjK D)), by
        change j11Conj (φ₂.1 (conjK D (omegaD D))) ∈ O11 i₂
        rw [conjK_omegaD, map_sub, map_intCast]
        have hsub : ((D : ℤ) : B11) - φ₂.1 (omegaD D) ∈ O11 i₂ :=
          (O11 i₂).sub_mem (intCast_mem (O11 i₂) D) φ₂.2
        rw [← mul_mem_R11_iff i₂]
        intro z hz
        have h1 : z * j11Conj (((D : ℤ) : B11) - φ₂.1 (omegaD D)) =
            j11Conj (j11Conj z * (((D : ℤ) : B11) - φ₂.1 (omegaD D))) := by
          rw [map_mul, j11Conj_invol]
        rw [h1]
        exact j11Conj_R11 i₂ ((mul_mem_R11_iff i₂ _).mpr hsub (j11Conj z) (j11Conj_R11 i₂ hz))⟩
      have hφ₂'_δ : φ₂'.1 ⟨0, 1⟩ = j11Conj (-(φ₂.1 ⟨0, 1⟩)) := by
        change j11Conj (φ₂.1 (conjK D ⟨0, 1⟩)) = j11Conj (-(φ₂.1 ⟨0, 1⟩))
        rw [show conjK D ⟨0, 1⟩ = -(⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) by ext <;> simp [conjK],
          map_neg]
      have hbij : {b ∈ (bimod11 i₁ i₂ : Set B11) |
          φ₁.1 ⟨0, 1⟩ * b = -b * φ₂.1 ⟨0, 1⟩ ∧ nrd b = nrdScale11 i₁ i₂ * (m : ℚ)}.ncard =
        {c ∈ (bimod11 i₁ i₂ : Set B11) |
          φ₁.1 ⟨0, 1⟩ * c = c * φ₂'.1 ⟨0, 1⟩ ∧ nrd c = nrdScale11 i₁ i₂ * ((m / 11 : ℕ) : ℚ)}.ncard := by
        refine Set.ncard_congr (fun b _ ↦ b * invB11 j11) ?_ ?_ ?_
        · rintro b ⟨hb, hanti, hnb⟩
          refine ⟨hb_div11 x₁ x₂ b hb hanti, ?_, ?_⟩
          · rw [hφ₂'_δ, j11Conj_eq_conjB11]
            change φ₁.1 ⟨0, 1⟩ * (b * invB11 j11) = (b * invB11 j11) * (j11 * (-(φ₂.1 ⟨0, 1⟩)) * invB11 j11)
            rw [← mul_assoc (φ₁.1 ⟨0, 1⟩), hanti]
            simp only [mul_assoc, ← mul_assoc (invB11 j11) j11, invB11_mul j11_ne_zero, one_mul,
              neg_mul, mul_neg]
          · rw [nrd_mul_B11, hnb, invB11_j11_eq,
              show nrd ((-1 / 11 : ℚ) • j11) = 1 / 11 by simp [nrd, j11]; norm_num]
            have hm11q : ((m / 11 : ℕ) : ℚ) * 11 = (m : ℚ) := by
              exact_mod_cast Nat.div_mul_cancel h11m
            linarith [show nrdScale11 i₁ i₂ * (m : ℚ) * (1 / 11) =
              nrdScale11 i₁ i₂ * (((m / 11 : ℕ) : ℚ) * 11) * (1 / 11) by rw [hm11q]]
        · intro b₁ b₂ _ _ heq
          have := congrArg (· * j11) heq
          rwa [mul_assoc, mul_assoc, invB11_mul j11_ne_zero, mul_one, mul_one] at this
        · rintro c ⟨hc, hcomm, hnc⟩
          refine ⟨c * j11, ⟨bimod11_mul_O11 i₁ i₂ hc (j11_mem_O11 i₂), ?_, ?_⟩, ?_⟩
          · have h1 := congrArg (· * j11) hcomm
            rw [hφ₂'_δ, j11Conj_eq_conjB11] at h1
            change φ₁.1 ⟨0, 1⟩ * c * j11 = c * (j11 * (-(φ₂.1 ⟨0, 1⟩)) * invB11 j11) * j11 at h1
            have h2 : c * (j11 * (-(φ₂.1 ⟨0, 1⟩)) * invB11 j11) * j11 = -(c * j11) * φ₂.1 ⟨0, 1⟩ := by
              calc c * (j11 * (-(φ₂.1 ⟨0, 1⟩)) * invB11 j11) * j11
                  = c * (j11 * (-(φ₂.1 ⟨0, 1⟩)) * (invB11 j11 * j11)) := by simp only [mul_assoc]
                _ = -(c * j11) * φ₂.1 ⟨0, 1⟩ := by
                    rw [invB11_mul j11_ne_zero, mul_one, mul_neg, mul_neg, neg_mul, mul_assoc]
            rw [h2, mul_assoc] at h1
            exact h1
          · rw [nrd_mul_B11, hnc, nrd_j11]
            have hm11q : ((m / 11 : ℕ) : ℚ) * 11 = (m : ℚ) := by
              exact_mod_cast Nat.div_mul_cancel h11m
            rw [mul_assoc, hm11q]
          · rw [mul_assoc, mul_invB11 j11_ne_zero, mul_one]
      have hC : clKAct11 hD_neg hD_fund (A⁻¹ * (CW11 hD_neg hD_fund hχ11 * B⁻¹))
          (⟦⟨i₁, φ₁⟩⟧ : X11 D) = ⟦⟨i₂, φ₂'⟩⟧ := by
        have h1 : (⟦⟨i₁, φ₁⟩⟧ : X11 D) = x₁.1 := Quotient.out_eq x₁.1
        have h2 : (⟦⟨i₂, φ₂'⟩⟧ : X11 D) = tau11 D (conjX11 D x₂.1) := by
          conv_rhs => rw [← Quotient.out_eq x₂.1]
          rfl
        rw [h1, h2]
        change clKAct11 hD_neg hD_fund (A⁻¹ * (CW11 hD_neg hD_fund hχ11 * B⁻¹))
            (clKAct11 hD_neg hD_fund A (baseX11 hD_neg hD_fund hχ11)) =
          tau11 D (conjX11 D (clKAct11 hD_neg hD_fund B (baseX11 hD_neg hD_fund hχ11)))
        rw [← clKAct11_mul, mul_inv_cancel_left, tau11_conjX11_clKAct11]
      have hcard := card_intertwining_11_eq hD_neg hD_fund (A⁻¹ * (CW11 hD_neg hD_fund hχ11 * B⁻¹)) hC hm11_pos
      rw [mul_inv_rev, inv_inv] at hcard
      rw [hbij]; exact_mod_cast hcard
    simp_rw [hterm, ← Finset.mul_sum]
    have hinner : ∀ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
        ∑ B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
          (GrossGenus.idealClassCount ((CW11 hD_neg hD_fund hχ11 * B⁻¹)⁻¹ * A) (m / 11) : ℂ) =
        RankinSelbergOne.rK hD_fund (m / 11) := by
      intro A
      let eqv : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ≃
          ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :=
        Equiv.mulRight ((CW11 hD_neg hD_fund hχ11)⁻¹ * A)
      have h1 := Equiv.sum_comp eqv (fun C ↦ (GrossGenus.idealClassCount C (m / 11) : ℂ))
      have h2 : ∀ B : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
          ((CW11 hD_neg hD_fund hχ11 * B⁻¹)⁻¹ * A) = eqv B := fun B ↦ by
        rw [mul_inv_rev, inv_inv, mul_assoc]; rfl
      simp_rw [h2]
      rw [h1]
      exact sum_idealClassCount_eq_rK hD_neg hD_fund hm11_pos
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have htheta : GrossTraceLocal.thetaKConstTerm hD_fund =
        (Fintype.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) : ℂ) /
          (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ) := by
      rw [GrossTraceLocal.thetaKConstTerm]
      exact (GrossGenus.classNumber_div_card_units_eq_rK_zero hD_neg hD_fund).symm
    rw [htheta]
    have hw_pos : 0 < Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ := by
      have := GrossGenus.card_units_O_D hD_neg hD_fund; split_ifs at this <;> omega
    have hw_ne : (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hw_pos.ne'
    field_simp [hw_ne]
  · -- `¬ 11 ∣ m`: every summand is empty!
    have hempty : ∀ x₁ x₂ : X11Pos hD_neg hD_fund hχ11,
        ({b ∈ (bimod11 x₁.1.out.1 x₂.1.out.1 : Set B11) |
          x₁.1.out.2.1 ⟨0, 1⟩ * b = -b * x₂.1.out.2.1 ⟨0, 1⟩ ∧
          nrd b = nrdScale11 x₁.1.out.1 x₂.1.out.1 * (m : ℚ)}.ncard : ℂ) = 0 := by
      intro x₁ x₂
      suffices h : {b ∈ (bimod11 x₁.1.out.1 x₂.1.out.1 : Set B11) |
          x₁.1.out.2.1 ⟨0, 1⟩ * b = -b * x₂.1.out.2.1 ⟨0, 1⟩ ∧
          nrd b = nrdScale11 x₁.1.out.1 x₂.1.out.1 * (m : ℚ)} = ∅ by
        rw [h, Set.ncard_empty, Nat.cast_zero]
      rw [Set.eq_empty_iff_forall_notMem]
      rintro b ⟨hb, hanti, hnb⟩
      have hbj := hb_div11 x₁ x₂ b hb hanti
      obtain ⟨k, hk⟩ := nrd_bimod11_int x₁.1.out.1 x₂.1.out.1 hbj
      have hsc_pos : (0 : ℚ) < nrdScale11 x₁.1.out.1 x₂.1.out.1 := by
        dsimp only [nrdScale11]; split_ifs <;> norm_num
      have hq : nrd (b * invB11 j11) = nrdScale11 x₁.1.out.1 x₂.1.out.1 * (m : ℚ) / 11 := by
        rw [nrd_mul_B11, hnb, invB11_j11_eq,
          show nrd ((-1 / 11 : ℚ) • j11) = 1 / 11 by simp [nrd, j11]; norm_num]; ring
      rw [hk] at hq
      have hmz : (m : ℤ) = 11 * k := by
        have : ((m : ℤ) : ℚ) = ((11 * k : ℤ) : ℚ) := by
          push_cast; apply mul_left_cancel₀ hsc_pos.ne'; linarith
        exact_mod_cast this
      have hk_nonneg : 0 ≤ k := by omega
      exact h11m ⟨k.toNat, by omega⟩
    simp_rw [hempty, Finset.sum_const_zero, mul_zero]

/-! ### Section 5a: Genus theory for Level 11 (odd and even prime discriminants) -/

private lemma primeDiscrsOf_props11 {D : ℤ} [NeZero D.natAbs]
    (_hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund) :
    let p := GrossTraceLocal.primeOfPrimeDiscr P
    p.Prime ∧ (∃ k, 1 ≤ k ∧ P.natAbs = p ^ k) ∧ P ∣ D ∧ p ∣ D.natAbs ∧
      (∀ m : ℕ, Nat.Coprime m P.natAbs ↔ Nat.Coprime m p) ∧ p ≠ 11 := by
  have hP_pd : TauCeti.Multiquadratic.IsPrimeDiscriminant P :=
    GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  have hp_prime : (GrossTraceLocal.primeOfPrimeDiscr P).Prime :=
    GrossTraceLocal.primeOfPrimeDiscr_prime hP_pd
  obtain ⟨k, hk1, hk_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP_pd
  have hP_dvd_D : P ∣ D := by
    rw [← GrossGenus.primeDiscrsOf_prod hD_fund]
    exact Finset.dvd_prod_of_mem id hP
  have hP_natAbs_dvd : P.natAbs ∣ D.natAbs := Int.natAbs_dvd_natAbs.mpr hP_dvd_D
  have hp_dvd_D : GrossTraceLocal.primeOfPrimeDiscr P ∣ D.natAbs :=
    dvd_trans (hk_eq ▸ dvd_pow_self _ (by omega)) hP_natAbs_dvd
  have hcop_iff : ∀ m : ℕ, Nat.Coprime m P.natAbs ↔ Nat.Coprime m (GrossTraceLocal.primeOfPrimeDiscr P) := by
    intro m
    rw [hk_eq]
    constructor
    · intro h; exact h.coprime_dvd_right (dvd_pow_self _ (by omega))
    · intro h; exact h.pow_right k
  have hp_ne11 : GrossTraceLocal.primeOfPrimeDiscr P ≠ 11 := by
    intro heq
    have h11_dvd : 11 ∣ D.natAbs := heq ▸ hp_dvd_D
    have h11_not_cop : ¬ Nat.Coprime 11 D.natAbs := by
      intro hc
      have : 11 ∣ 1 := hc ▸ Nat.dvd_gcd dvd_rfl h11_dvd
      omega
    have h11_not_unit : ¬ IsUnit ((11 : ℕ) : ZMod D.natAbs) := by
      rwa [ZMod.isUnit_iff_coprime]
    have hzero : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = 0 := by
      rw [TauTrack.S75.TwistFricke.chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
      have h0 : TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD_fund ((11 : ℕ) : ZMod D.natAbs) = 0 :=
        MulChar.map_nonunit _ h11_not_unit
      simpa using congrArg (fun z : ℤ ↦ (z : ℂ)) h0
    rw [hzero] at hχ11
    norm_num at hχ11
  exact ⟨hp_prime, ⟨k, hk1, hk_eq⟩, hP_dvd_D, hp_dvd_D, hcop_iff, hp_ne11⟩

private lemma chiD_sq_eq_one_of_coprime11 {D : ℤ} [NeZero D.natAbs]
    (hD : Int.IsFundamentalDiscr D) {a : ℤ} (hcop : Nat.Coprime a.natAbs D.natAbs) :
    (TauTrack.S75.TwistFricke.chiD hD a) ^ 2 = 1 := by
  have h1 : TauTrack.S75.TwistFricke.chiD hD a =
      (TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD a : ℂ) := by
    rw [TauTrack.S75.TwistFricke.chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
  rw [h1]
  have hu : IsUnit (a : ZMod D.natAbs) := by
    rw [← ZMod.natCast_zmod_val (a : ZMod D.natAbs), ZMod.isUnit_iff_coprime]
    have hcop_z : IsCoprime a (D.natAbs : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop
    have hval : Nat.Coprime (a : ZMod D.natAbs).val D.natAbs := by
      have hmod : ((a : ZMod D.natAbs).val : ℤ) ≡ a [ZMOD (D.natAbs : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]; simp
      have hcop' : IsCoprime ((a : ZMod D.natAbs).val : ℤ) (D.natAbs : ℤ) := by
        obtain ⟨k, hk⟩ := hmod.symm.dvd
        obtain ⟨u, v, huv⟩ := hcop_z
        refine ⟨u, v - u * k, ?_⟩
        linear_combination huv + u * hk
      simpa [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_abs] using hcop'
    exact hval
  obtain ⟨u, hu_eq⟩ := hu
  have hunit : IsUnit (TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD (u : ZMod D.natAbs)) :=
    u.isUnit.map (TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD).toMonoidHom
  rcases Int.isUnit_iff.mp hunit with hval | hval
  · rw [← hu_eq, hval]; norm_num
  · rw [← hu_eq, hval]; norm_num

set_option maxHeartbeats 800000 in
private lemma genusChar_mk0_eq_chiD11 {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund)
    (I : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))))
    (hcop : Nat.Coprime (Ideal.absNorm I.1) (GrossTraceLocal.primeOfPrimeDiscr P)) :
    let hP_fund := (GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP).isFundamentalDiscr
    letI : NeZero P.natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr hP_fund
    (GrossGenus.genusCharClassGroup hD_neg hD_fund
      (Finset.singleton_subset_iff.mpr hP) (ClassGroup.mk0 I) : ℂ) =
      TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I.1) := by
  intro hP_fund
  let : NeZero P.natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr hP_fund
  have hP_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  have hp_prime : (GrossTraceLocal.primeOfPrimeDiscr P).Prime := GrossTraceLocal.primeOfPrimeDiscr_prime hP_pd
  obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP_pd
  have hcop_P_iff : ∀ m : ℕ, Nat.Coprime m P.natAbs ↔ Nat.Coprime m (GrossTraceLocal.primeOfPrimeDiscr P) := fun m ↦ by
    rw [hkP_eq]
    exact ⟨fun h ↦ h.coprime_dvd_right (dvd_pow_self _ (by omega)), fun h ↦ h.pow_right kP⟩
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let χP : ClassGroup (𝓞 K) →* ℤˣ :=
    GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP)
  suffices h : ∀ (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥),
      Nat.Coprime (Ideal.absNorm J) (GrossTraceLocal.primeOfPrimeDiscr P) →
      (χP (ClassGroup.mk0 ⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩) : ℂ) =
        TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm J) by
    exact h I.1 (nonZeroDivisors.ne_zero I.2) hcop
  intro J hJ hJ_cop
  classical
  refine UniqueFactorizationMonoid.induction_on_prime (α := Ideal (𝓞 K)) J
    (fun h ↦ absurd Submodule.zero_eq_bot h) ?_ ?_ hJ hJ_cop
  · intro u hu _ _
    have hu_top : u = ⊤ := Ideal.isUnit_iff.mp hu
    subst hu_top
    have hmk : ClassGroup.mk0 (⟨⊤, mem_nonZeroDivisors_of_ne_zero top_ne_bot⟩ : nonZeroDivisors (Ideal (𝓞 K))) = 1 := by
      rw [ClassGroup.mk0_eq_one_iff]; exact ⟨1, by simp⟩
    rw [hmk, map_one, Ideal.absNorm_top]; simp
  · intro a 𝔮 ha h𝔮 ih _ hqa_cop
    have h𝔮_ne : 𝔮 ≠ ⊥ := h𝔮.ne_zero
    have h𝔮_prime : 𝔮.IsPrime := Ideal.isPrime_of_prime h𝔮
    rw [map_mul] at hqa_cop ⊢
    have h𝔮_cop : Nat.Coprime (Ideal.absNorm 𝔮) (GrossTraceLocal.primeOfPrimeDiscr P) := (Nat.coprime_mul_iff_left.mp hqa_cop).1
    have ha_cop : Nat.Coprime (Ideal.absNorm a) (GrossTraceLocal.primeOfPrimeDiscr P) := (Nat.coprime_mul_iff_left.mp hqa_cop).2
    have hmk_mul : ClassGroup.mk0 (⟨𝔮 * a, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero h𝔮_ne ha)⟩ :
        nonZeroDivisors (Ideal (𝓞 K))) =
        ClassGroup.mk0 ⟨𝔮, mem_nonZeroDivisors_of_ne_zero h𝔮_ne⟩ *
        ClassGroup.mk0 ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩ := by
      rw [← map_mul]; rfl
    rw [hmk_mul, map_mul, Units.val_mul, Int.cast_mul, Nat.cast_mul, map_mul, ih ha ha_cop]
    congr 1
    have h𝔮_max : 𝔮.IsMaximal := h𝔮_prime.isMaximal h𝔮_ne
    have hN_gt1 : 1 < Ideal.absNorm 𝔮 := by
      by_contra hle; exact h𝔮_max.ne_top (Ideal.absNorm_eq_one_iff.mp (by
        have := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔮_ne); omega))
    have hex : ∃ k : ℕ, 1 < k ∧ (k : 𝓞 K) ∈ 𝔮 := ⟨Ideal.absNorm 𝔮, hN_gt1, Ideal.absNorm_mem 𝔮⟩
    let q := Nat.find hex
    have hq_spec := Nat.find_spec hex
    have hq_prime : q.Prime := by
      rw [Nat.prime_def_lt']
      refine ⟨hq_spec.1, fun d hd1 hd_lt hdvd ↦ ?_⟩
      obtain ⟨m, hm⟩ := hdvd
      have hmul : (d : 𝓞 K) * (m : 𝓞 K) ∈ 𝔮 := by
        have : (q : 𝓞 K) = (d : 𝓞 K) * (m : 𝓞 K) := by exact_mod_cast hm
        rw [← this]; exact hq_spec.2
      rcases h𝔮_prime.mem_or_mem hmul with h | h
      · exact Nat.find_min hex hd_lt ⟨hd1, h⟩
      · have hm1 : 1 < m := by nlinarith
        have hm_lt : m < q := by nlinarith
        exact Nat.find_min hex hm_lt ⟨hm1, h⟩
    have hnorm_q : Ideal.absNorm (Ideal.span {(q : 𝓞 K)}) = q ^ 2 := by
      rw [Ideal.absNorm_span_singleton]
      have hpeq : (q : 𝓞 K) = algebraMap ℤ (𝓞 K) (q : ℤ) := by norm_cast
      rw [hpeq, Algebra.norm_algebraMap]
      have hfin : Module.finrank ℤ (𝓞 K) = 2 := by
        have := NumberField.RingOfIntegers.rank K
        rw [QuadraticAlgebra.finrank_eq_two] at this; exact_mod_cast this
      rw [hfin]; simp
    obtain ⟨𝔮', h𝔮'⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_spec.2))
    have hprod_norm : Ideal.absNorm 𝔮 * Ideal.absNorm 𝔮' = q ^ 2 := by
      have := congrArg Ideal.absNorm h𝔮'; rw [map_mul, hnorm_q] at this; exact this.symm
    rcases (Nat.dvd_prime_pow hq_prime).mp ⟨Ideal.absNorm 𝔮', hprod_norm.symm⟩ with ⟨k, hk_le, hk_eq⟩
    have hk_ne0 : k ≠ 0 := by intro h0; rw [h0, pow_zero] at hk_eq; omega
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · rw [pow_one] at hk_eq
      have h𝔮'_norm : Ideal.absNorm 𝔮' = q := by rw [hk_eq] at hprod_norm; nlinarith [hq_prime.two_le]
      have h𝔮'_ne : 𝔮' ≠ ⊥ := by intro hb; rw [hb, Ideal.absNorm_bot] at h𝔮'_norm; exact hq_prime.ne_zero h𝔮'_norm.symm
      have hqp_ne : q ≠ GrossTraceLocal.primeOfPrimeDiscr P := by
        intro heq; rw [hk_eq, heq, Nat.coprime_self] at h𝔮_cop
        exact hp_prime.ne_one h𝔮_cop
      have hq_cop_P : Nat.Coprime q P.natAbs :=
        (hcop_P_iff q).mpr ((Nat.coprime_primes hq_prime hp_prime).mpr hqp_ne)
      have hfiber_q : ∀ L : nonZeroDivisors (Ideal (𝓞 K)), Ideal.absNorm L.1 = q →
          L.1 = 𝔮 ∨ L.1 = 𝔮' := by
        intro L hLq
        have hL_ne : L.1 ≠ ⊥ := by
          intro hb; rw [hb, Ideal.absNorm_bot] at hLq; exact hq_prime.ne_zero hLq.symm
        have hq_mem : (q : 𝓞 K) ∈ L.1 := by rw [← hLq]; exact Ideal.absNorm_mem L.1
        have hdvd : L.1 ∣ 𝔮 * 𝔮' := by
          rw [← h𝔮']; exact Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_mem))
        have hL_ne_top : L.1 ≠ ⊤ := by intro ht; rw [ht, Ideal.absNorm_top] at hLq; exact hq_prime.ne_one hLq.symm
        have hL_prime : L.1.IsPrime := by
          refine Ideal.IsMaximal.isPrime ⟨⟨hL_ne_top, fun M hLM ↦ ?_⟩⟩
          obtain ⟨N, hN⟩ := Ideal.dvd_iff_le.mpr hLM.le
          have hm := congrArg Ideal.absNorm hN; rw [map_mul, hLq] at hm
          rcases (Nat.dvd_prime hq_prime).mp ⟨Ideal.absNorm N, hm⟩ with h1 | h2
          · exact Ideal.absNorm_eq_one_iff.mp h1
          · exfalso; have hN1 : Ideal.absNorm N = 1 := by rw [h2] at hm; nlinarith [hq_prime.two_le]
            rw [Ideal.absNorm_eq_one_iff.mp hN1, Ideal.mul_top] at hN; exact hLM.ne hN
        rw [Ideal.dvd_iff_le] at hdvd
        rcases hL_prime.mul_le.mp hdvd with hle | hle
        · left; exact ((h𝔮_prime.isMaximal h𝔮_ne).eq_of_le hL_prime.ne_top hle).symm
        · have h𝔮'_ne_top : 𝔮' ≠ ⊤ := by intro ht; rw [ht, Ideal.absNorm_top] at h𝔮'_norm; exact hq_prime.ne_one h𝔮'_norm.symm
          have h𝔮'_prime : 𝔮'.IsPrime := by
            refine Ideal.IsMaximal.isPrime ⟨⟨h𝔮'_ne_top, fun M hM ↦ ?_⟩⟩
            obtain ⟨N, hN⟩ := Ideal.dvd_iff_le.mpr hM.le
            have hm := congrArg Ideal.absNorm hN; rw [map_mul, h𝔮'_norm] at hm
            rcases (Nat.dvd_prime hq_prime).mp ⟨Ideal.absNorm N, hm⟩ with h1 | h2
            · exact Ideal.absNorm_eq_one_iff.mp h1
            · exfalso; have hN1 : Ideal.absNorm N = 1 := by rw [h2] at hm; nlinarith [hq_prime.two_le]
              rw [Ideal.absNorm_eq_one_iff.mp hN1, Ideal.mul_top] at hN; exact hM.ne hN
          right; exact ((h𝔮'_prime.isMaximal h𝔮'_ne).eq_of_le hL_prime.ne_top hle).symm
      let 𝔮₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨𝔮, mem_nonZeroDivisors_of_ne_zero h𝔮_ne⟩
      let 𝔮'₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨𝔮', mem_nonZeroDivisors_of_ne_zero h𝔮'_ne⟩
      have hχ_eq : χP (ClassGroup.mk0 𝔮'₀) = χP (ClassGroup.mk0 𝔮₀) := by
        have h1 : ClassGroup.mk0 𝔮₀ * ClassGroup.mk0 𝔮'₀ = 1 := by
          rw [← map_mul, ClassGroup.mk0_eq_one_iff]
          exact ⟨(q : 𝓞 K), h𝔮'.symm⟩
        have h2 : ClassGroup.mk0 𝔮'₀ = (ClassGroup.mk0 𝔮₀)⁻¹ := eq_inv_of_mul_eq_one_right h1
        rw [h2, map_inv]
        rcases Int.units_eq_one_or (χP (ClassGroup.mk0 𝔮₀)) with hv | hv <;> simp [hv]
      have hgen := GrossGenus.sum_genusChar_idealClassCount_eq_rGenus hD_neg hD_fund
        (Finset.singleton_subset_iff.mpr hP) q
      dsimp only at hgen
      have hlhs : ∑ A : ClassGroup (𝓞 K),
          (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) A : ℂ) *
            (GrossGenus.idealClassCount (D := D) A q : ℂ) =
          ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * (χP (ClassGroup.mk0 𝔮₀) : ℂ) := by
        have hfib : ∀ A : ClassGroup (𝓞 K),
            (χP A : ℂ) * (GrossGenus.idealClassCount (D := D) A q : ℂ) =
              ∑ L ∈ (Ideal.absNormFiber (𝓞 K) q).filter (fun L ↦ ClassGroup.mk0 L = A),
                (χP (ClassGroup.mk0 L) : ℂ) := by
          intro A
          rw [GrossGenus.idealClassCount, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun L hL ↦ ?_
          rw [Finset.mem_filter] at hL; simp [hL.2]
        change ∑ A : ClassGroup (𝓞 K), (χP A : ℂ) * (GrossGenus.idealClassCount (D := D) A q : ℂ) = _
        simp_rw [hfib]
        have hfw : ∑ A : ClassGroup (𝓞 K),
            ∑ L ∈ (Ideal.absNormFiber (𝓞 K) q).filter (fun L ↦ ClassGroup.mk0 L = A),
              (χP (ClassGroup.mk0 L) : ℂ) =
            ∑ L ∈ Ideal.absNormFiber (𝓞 K) q, (χP (ClassGroup.mk0 L) : ℂ) :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
        rw [hfw]
        have hconst : ∀ L ∈ Ideal.absNormFiber (𝓞 K) q,
            (χP (ClassGroup.mk0 L) : ℂ) = (χP (ClassGroup.mk0 𝔮₀) : ℂ) := by
          intro L hL
          rcases hfiber_q L (Ideal.mem_absNormFiber.mp hL) with h1 | h1
          · have : L = 𝔮₀ := Subtype.ext h1; rw [this]
          · have : L = 𝔮'₀ := Subtype.ext h1; rw [this, hχ_eq]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      set D₁ := ∏ Q ∈ ({P} : Finset ℤ), Q
      set D₂ := ∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund \ {P}, Q
      have h₁_fund := GrossGenus.isFundamentalDiscr_prod_subset hD_fund (Finset.singleton_subset_iff.mpr hP)
      have h₂_fund := GrossGenus.isFundamentalDiscr_prod_subset hD_fund
        (Finset.sdiff_subset (s := GrossGenus.primeDiscrsOf hD_fund) (t := {P}))
      let : NeZero D₁.natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr h₁_fund
      let : NeZero D₂.natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr h₂_fund
      have hP_prod : D₁ = P := Finset.prod_singleton _ _
      have hrG_q : GrossGenus.rGenus D₁ D₂ h₁_fund h₂_fund q =
          TauTrack.S75.TwistFricke.chiD hP_fund q + TauTrack.S75.TwistFricke.chiD h₂_fund q := by
        rw [GrossGenus.rGenus, hq_prime.divisors, Finset.sum_pair hq_prime.ne_one.symm]
        simp only [Nat.div_one, Nat.div_self hq_prime.pos, Nat.cast_one, map_one, one_mul, mul_one]
        have hcongr : TauTrack.S75.TwistFricke.chiD h₁_fund q = TauTrack.S75.TwistFricke.chiD hP_fund q := by
          have : ∀ (E₁ E₂ : ℤ) [NeZero E₁.natAbs] [NeZero E₂.natAbs]
              (h₁ : Int.IsFundamentalDiscr E₁) (h₂ : Int.IsFundamentalDiscr E₂) (_ : E₁ = E₂),
              TauTrack.S75.TwistFricke.chiD h₁ q = TauTrack.S75.TwistFricke.chiD h₂ q := by
            rintro E₁ E₂ _ _ h₁ h₂ rfl; rfl
          exact this _ _ _ _ hP_prod
        rw [hcongr, add_comm]
      have hgen' : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * (χP (ClassGroup.mk0 𝔮₀) : ℂ) =
          TauTrack.S75.TwistFricke.chiD hP_fund q + TauTrack.S75.TwistFricke.chiD h₂_fund q := by
        rw [← hlhs, ← hrG_q]; exact hgen
      have hcard_rK : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) =
          1 + TauTrack.S75.TwistFricke.chiD hD_fund q := by
        have h1 := sum_idealClassCount_eq_rK hD_neg hD_fund hq_prime.pos
        have hsum_card : ∑ A : ClassGroup (𝓞 K), (GrossGenus.idealClassCount (D := D) A q : ℂ) =
            ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) := by
          have hfib : ∀ A : ClassGroup (𝓞 K), (GrossGenus.idealClassCount (D := D) A q : ℂ) =
              ∑ _ ∈ (Ideal.absNormFiber (𝓞 K) q).filter (fun L ↦ ClassGroup.mk0 L = A), (1 : ℂ) := by
            intro A
            change (((Ideal.absNormFiber (𝓞 K) q).filter (fun L ↦ ClassGroup.mk0 L = A)).card : ℂ) = _
            rw [Finset.card_eq_sum_ones, Nat.cast_sum]
            simp only [Nat.cast_one]
          simp_rw [hfib]
          have hfw : ∑ A : ClassGroup (𝓞 K),
              ∑ _ ∈ (Ideal.absNormFiber (𝓞 K) q).filter (fun L ↦ ClassGroup.mk0 L = A), (1 : ℂ) =
              ∑ _ ∈ Ideal.absNormFiber (𝓞 K) q, (1 : ℂ) :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
          rw [hfw, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum_card] at h1
        rw [h1, RankinSelbergOne.rK, hq_prime.divisors, Finset.sum_pair hq_prime.ne_one.symm]
        simp
      have hcop_P_D₂ : IsCoprime P D₂ := by
        have := GrossGenus.isCoprime_prod_sdiff hD_fund (Finset.singleton_subset_iff.mpr hP)
        rwa [Finset.prod_singleton] at this
      have hPD₂ : P * D₂ = D := by
        have h1 : (∏ Q ∈ ({P} : Finset ℤ), Q) * D₂ = ∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund, Q := by
          rw [← Finset.prod_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr hP)]
        rwa [Finset.prod_singleton, GrossGenus.primeDiscrsOf_prod hD_fund] at h1
      have hchi_mul : TauTrack.S75.TwistFricke.chiD hD_fund (q : ℤ) =
          TauTrack.S75.TwistFricke.chiD hP_fund (q : ℤ) * TauTrack.S75.TwistFricke.chiD h₂_fund (q : ℤ) := by
        have hmul := TauCeti.Multiquadratic.fundamentalDiscriminantChar_mul hP_fund h₂_fund hcop_P_D₂ (q : ℤ)
        have hcongr : TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD_fund (q : ℤ) =
            TauCeti.Multiquadratic.fundamentalDiscriminantChar (P * D₂) (hP_fund.mul h₂_fund hcop_P_D₂) (q : ℤ) := by
          have : ∀ (E₁ E₂ : ℤ) (h₁ : Int.IsFundamentalDiscr E₁) (h₂ : Int.IsFundamentalDiscr E₂)
              (_ : E₁ = E₂),
              TauCeti.Multiquadratic.fundamentalDiscriminantChar E₁ h₁ (q : ℤ) =
              TauCeti.Multiquadratic.fundamentalDiscriminantChar E₂ h₂ (q : ℤ) := by
            rintro E₁ E₂ h₁ h₂ rfl; rfl
          exact this _ _ _ _ hPD₂.symm
        simp only [TauTrack.S75.TwistFricke.chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
        rw [← Int.cast_mul]
        congr 1
        exact hcongr.trans hmul
      have hchiP_sq : (TauTrack.S75.TwistFricke.chiD hP_fund (q : ℤ)) ^ 2 = 1 :=
        chiD_sq_eq_one_of_coprime11 hP_fund (by rw [Int.natAbs_natCast]; exact hq_cop_P)
      have hcard_pos : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) ≠ 0 := by
        have hmem : 𝔮₀ ∈ Ideal.absNormFiber (𝓞 K) q := Ideal.mem_absNormFiber.mpr hk_eq
        exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨𝔮₀, hmem⟩).ne'
      have hmagic : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * TauTrack.S75.TwistFricke.chiD hP_fund (q : ℤ) =
          TauTrack.S75.TwistFricke.chiD hP_fund (q : ℤ) + TauTrack.S75.TwistFricke.chiD h₂_fund (q : ℤ) := by
        have hcr : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) = 1 + TauTrack.S75.TwistFricke.chiD hD_fund (q : ℤ) := by
          simpa using hcard_rK
        rw [hcr, hchi_mul]
        linear_combination (TauTrack.S75.TwistFricke.chiD h₂_fund (q : ℤ)) * hchiP_sq
      have hmul_eq : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * (χP (ClassGroup.mk0 𝔮₀) : ℂ) =
          ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * TauTrack.S75.TwistFricke.chiD hP_fund (q : ℤ) := by
        have hgen'' : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * (χP (ClassGroup.mk0 𝔮₀) : ℂ) =
            TauTrack.S75.TwistFricke.chiD hP_fund (q : ℤ) + TauTrack.S75.TwistFricke.chiD h₂_fund (q : ℤ) := by
          simpa using hgen'
        exact hgen''.trans hmagic.symm
      rw [hk_eq]
      have hres := mul_left_cancel₀ hcard_pos hmul_eq
      simpa using hres
    · have h𝔮'1 : Ideal.absNorm 𝔮' = 1 := by rw [hk_eq] at hprod_norm; nlinarith [hq_prime.two_le]
      rw [Ideal.absNorm_eq_one_iff.mp h𝔮'1, Ideal.mul_top] at h𝔮'
      have hmk1 : ClassGroup.mk0 (⟨𝔮, mem_nonZeroDivisors_of_ne_zero h𝔮_ne⟩ : nonZeroDivisors (Ideal (𝓞 K))) = 1 := by
        rw [ClassGroup.mk0_eq_one_iff]; exact ⟨(q : 𝓞 K), h𝔮'.symm⟩
      rw [hmk1, map_one, Units.val_one, Int.cast_one, hk_eq, Nat.cast_pow, map_pow]
      have hq_cop_P : Nat.Coprime q P.natAbs := by
        rw [hk_eq] at h𝔮_cop
        exact (hcop_P_iff q).mpr (Nat.Coprime.coprime_dvd_left (dvd_pow_self q (by decide : 2 ≠ 0)) h𝔮_cop)
      have hsq : (TauTrack.S75.TwistFricke.chiD hP_fund (q : ℤ)) ^ 2 = 1 :=
        chiD_sq_eq_one_of_coprime11 hP_fund (by rw [Int.natAbs_natCast]; exact hq_cop_P)
      simpa using hsq.symm

set_option maxHeartbeats 800000 in
/-- For every `P ∈ primeDiscrsOf hD_fund` (odd or even) with `p = primeOfPrimeDiscr P`,
there exists a ramified prime ideal `𝔭` above `p` (`𝔭 * 𝔭 = (p)`, `absNorm 𝔭 = p`, `conjIdeal 𝔭 = 𝔭`)
and an ideal `J₀` in the same class with `Nat.Coprime (absNorm J₀) p`. -/
private lemma ramifiedPrimeOfDvd11 {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund) :
    let K := QuadraticAlgebra ℚ (D : ℚ) 0
    let p := GrossTraceLocal.primeOfPrimeDiscr P
    ∃ (𝔭 J₀ : nonZeroDivisors (Ideal (𝓞 K))),
      𝔭.1.IsPrime ∧ Ideal.absNorm 𝔭.1 = p ∧ 𝔭.1 * 𝔭.1 = Ideal.span {(p : 𝓞 K)} ∧
      conjIdeal 𝔭.1 = 𝔭.1 ∧
      Nat.Coprime (Ideal.absNorm J₀.1) p ∧ ClassGroup.mk0 J₀ = ClassGroup.mk0 𝔭 := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hP_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  have hp : (GrossTraceLocal.primeOfPrimeDiscr P).Prime := GrossTraceLocal.primeOfPrimeDiscr_prime hP_pd
  set p := GrossTraceLocal.primeOfPrimeDiscr P
  obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP_pd
  have hP_dvd_D : P ∣ D := by
    rw [← GrossGenus.primeDiscrsOf_prod hD_fund]
    exact Finset.dvd_prod_of_mem id hP
  have hp_dvd_D : p ∣ D.natAbs :=
    dvd_trans (hkP_eq ▸ dvd_pow_self _ (by omega)) (Int.natAbs_dvd_natAbs.mpr hP_dvd_D)
  -- Construct `πK ∈ 𝓞 K` with `πK * πK ∈ (p)` (or `(1 + ...)`), `πK ∉ (p)`, and `p ∣ norm πK`, `p^2 ∤ norm πK`!
  have hπ_ex : ∃ πK : 𝓞 K, πK ∉ Ideal.span {(p : 𝓞 K)} ∧
      (∃ u : 𝓞 K, πK * πK = (p : 𝓞 K) * u) ∧
      (∃ m₀ : ℕ, Ideal.absNorm (Ideal.span {πK}) = p * m₀ ∧ Nat.Coprime m₀ p) ∧
      conjOK πK ∈ Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {πK} := by
    by_cases hp2 : p = 2
    · -- Even prime `p = 2`: `4 ∣ D`, write `D = 4 * d₀`.
      have hD_even : 4 ∣ D := by
        rcases TauCeti.Multiquadratic.isPrimeDiscriminant_iff.mp hP_pd with hev | ⟨q, _, hqodd, rfl⟩
        · rcases TauCeti.Multiquadratic.isEvenPrimeDiscriminant_iff.mp hev with rfl | rfl | rfl
          · exact dvd_trans (by decide : (4 : ℤ) ∣ -4) hP_dvd_D
          · exact dvd_trans (by decide : (4 : ℤ) ∣ 8) hP_dvd_D
          · exact dvd_trans (by decide : (4 : ℤ) ∣ -8) hP_dvd_D
        · exfalso
          have hP_odd : Odd (TauCeti.Multiquadratic.oddPrimeDiscriminant q).natAbs := by
            rw [TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs]; exact hqodd
          rw [hkP_eq] at hP_odd
          change Odd (p ^ kP) at hP_odd
          rw [hp2] at hP_odd
          have h2 : 2 ∣ 2 ^ kP := dvd_pow_self 2 (by omega)
          obtain ⟨r, hr⟩ := hP_odd
          obtain ⟨s, hs⟩ := h2
          omega
      obtain ⟨d₀, hd₀⟩ := hD_even
      have hω_int : IsIntegral ℤ (⟨0, (1 / 2 : ℚ)⟩ : K) := by
        rw [mem_O_K_iff_exists_int hD_neg hD_fund]
        refine ⟨-2 * d₀, 1, ?_⟩
        change (⟨0, (1 / 2 : ℚ)⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) =
          ⟨((-2 * d₀ : ℤ) : ℚ), 0⟩ + ⟨(1 : ℚ), 0⟩ * omegaD D
        ext
        · simp only [omegaD, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, hd₀]
          push_cast; ring
        · simp only [omegaD, QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul]
          ring
      let ωK : 𝓞 K := ⟨⟨0, (1 / 2 : ℚ)⟩, hω_int⟩
      have hω_sq : ωK * ωK = (d₀ : 𝓞 K) := by
        apply Subtype.ext
        change (⟨0, (1 / 2 : ℚ)⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) * ⟨0, (1 / 2 : ℚ)⟩ =
          ⟨(d₀ : ℚ), 0⟩
        ext
        · simp only [QuadraticAlgebra.re_mul, hd₀]; push_cast; ring
        · simp only [QuadraticAlgebra.im_mul]; ring
      have hω_not_span : ∀ a : ℤ, (a : 𝓞 K) + ωK ∉ Ideal.span {(p : 𝓞 K)} := by
        intro a hmem
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
        obtain ⟨x, y, hxy⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund (r : K)).mp
          (NumberField.RingOfIntegers.isIntegral r).algebraMap
        have him : (1 / 2 : ℚ) = 2 * ((y : ℚ) * (1 / 2)) := by
          have hval : ((a : 𝓞 K) + ωK : K) = (p : K) * (r : K) := congrArg (fun z : 𝓞 K ↦ (z : K)) hr
          have hl : (((a : 𝓞 K) + ωK : K)).im = 1 / 2 := by
            change ((a : QuadraticAlgebra ℚ (D : ℚ) 0) + ⟨0, 1 / 2⟩).im = 1 / 2
            simp [QuadraticAlgebra.im_intCast]
          have hrim : (r : K).im = (y : ℚ) * (1 / 2) := by
            rw [hxy]
            change ((x : QuadraticAlgebra ℚ (D : ℚ) 0) + (y : QuadraticAlgebra ℚ (D : ℚ) 0) * omegaD D).im = _
            simp [omegaD, QuadraticAlgebra.im_intCast]
          have hr' : ((p : K) * (r : K)).im = 2 * (r : K).im := by
            rw [hp2]
            change (((2 : ℕ) : QuadraticAlgebra ℚ (D : ℚ) 0) * (r : K)).im = 2 * (r : K).im
            rw [Nat.cast_ofNat, two_mul]; simp; ring
          have := congrArg QuadraticAlgebra.im hval
          rw [hl, hr', hrim] at this
          exact this
        have : (1 : ℚ) = 2 * (y : ℚ) := by linarith
        have : (1 : ℤ) = 2 * y := by exact_mod_cast this
        omega
      have hd₀_sqfree : ¬ (4 : ℤ) ∣ d₀ := by
        intro h4d
        obtain ⟨r, rfl⟩ := h4d
        rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨hmod, _⟩ | ⟨_, hsf, _⟩
        · omega
        · have hdiv : D / 4 = 4 * r := by omega
          rw [hdiv] at hsf
          have h2u : IsUnit (2 : ℤ) := hsf 2 ⟨r, by ring⟩
          rcases Int.isUnit_iff.mp h2u with h | h <;> omega
      by_cases hd₀_even : (2 : ℤ) ∣ d₀
      · -- `d₀ ≡ 2 mod 4` (`P = ±8`): take `πK = ωK`!
        obtain ⟨k₀, hk₀⟩ := hd₀_even
        have hk₀_odd : Odd k₀.natAbs := by
          by_contra hev
          rw [Nat.not_odd_iff_even] at hev
          obtain ⟨r, hr⟩ := even_iff_two_dvd.mp hev
          have : (2 : ℤ) ∣ k₀ := Int.natCast_dvd.mpr ⟨r, by omega⟩
          obtain ⟨s, rfl⟩ := this
          exact hd₀_sqfree ⟨s, by omega⟩
        refine ⟨ωK, by simpa using hω_not_span 0, ⟨(k₀ : 𝓞 K), by rw [hω_sq, hp2, hk₀]; push_cast; rfl⟩,
          ⟨k₀.natAbs, ?_, by rw [hp2]; exact (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h ↦ by
            obtain ⟨r, hr⟩ := hk₀_odd; obtain ⟨s, hs⟩ := h; omega)).symm⟩, ?_⟩
        · rw [hp2]
          have hnorm := absNorm_span_singleton_eq_norm_K hD_neg ωK
          have hval : (ωK.1.re ^ 2 - (D : ℚ) * ωK.1.im ^ 2) = (-d₀ : ℚ) := by
            change (0 : ℚ) ^ 2 - (D : ℚ) * (1 / 2) ^ 2 = -d₀; rw [hd₀]; push_cast; ring
          rw [hval] at hnorm
          have hpos : 0 < -d₀ := by omega
          have hnat : (Ideal.absNorm (Ideal.span {ωK}) : ℤ) = -d₀ := by exact_mod_cast hnorm
          have hnat' : Ideal.absNorm (Ideal.span {ωK}) = (-d₀).natAbs := by omega
          rw [hnat', Int.natAbs_neg, hk₀, Int.natAbs_mul]; norm_num
        · have hconj : conjOK ωK = -ωK := by
            apply Subtype.ext; change (⟨ωK.1.re, -ωK.1.im⟩ : K) = -ωK.1
            dsimp only [K]; ext <;> simp [ωK]
          rw [hconj]
          exact Ideal.mem_sup_right (Submodule.neg_mem _ (Ideal.subset_span rfl))
      · -- `d₀ ≡ 3 mod 4` (`P = -4`): take `πK = 1 + ωK`!
        have hd₀_mod4 : d₀ % 4 = 3 := by
          rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨hmod, _⟩ | ⟨_, _, h4⟩
          · omega
          · have hdiv : D / 4 = d₀ := by omega
            rw [hdiv] at h4
            have h2 : d₀ % 2 ≠ 0 := fun h ↦ hd₀_even (Int.dvd_of_emod_eq_zero h)
            rcases h4 with h | h <;> omega
        have h1d₀ : (2 : ℤ) ∣ 1 + d₀ := ⟨(1 + d₀) / 2, by omega⟩
        obtain ⟨k₁, hk₁⟩ := h1d₀
        have hnorm_val : (1 - d₀) = 2 * ((1 - d₀) / 2) ∧ Odd ((1 - d₀) / 2).natAbs := by
          constructor <;> [omega; skip]
          have : ((1 - d₀) / 2) % 2 = 1 := by omega
          have hpos : 0 ≤ (1 - d₀) / 2 := by omega
          exact ⟨(((1 - d₀) / 2).natAbs - 1) / 2, by omega⟩
        refine ⟨1 + ωK, by simpa using hω_not_span 1,
          ⟨(k₁ : 𝓞 K) + ωK, ?_⟩,
          ⟨((1 - d₀) / 2).natAbs, ?_, ?_⟩, ?_⟩
        · rw [hp2]; push_cast
          calc (1 + ωK) * (1 + ωK) = 1 + 2 * ωK + ωK * ωK := by ring
            _ = (1 + (d₀ : 𝓞 K)) + 2 * ωK := by rw [hω_sq]; ring
            _ = 2 * ((k₁ : 𝓞 K) + ωK) := by
                have : (1 + (d₀ : 𝓞 K)) = 2 * (k₁ : 𝓞 K) := by exact_mod_cast hk₁
                rw [this]; ring
        · rw [hp2]
          have hnorm := absNorm_span_singleton_eq_norm_K hD_neg (1 + ωK)
          have hval : ((1 + ωK).1.re ^ 2 - (D : ℚ) * (1 + ωK).1.im ^ 2) = (1 - d₀ : ℚ) := by
            change ((1 : ℚ) + 0) ^ 2 - (D : ℚ) * (0 + 1 / 2) ^ 2 = 1 - d₀
            rw [hd₀]; push_cast; ring
          rw [hval] at hnorm
          have hpos : 0 < 1 - d₀ := by omega
          have hnat : (Ideal.absNorm (Ideal.span {1 + ωK}) : ℤ) = 1 - d₀ := by exact_mod_cast hnorm
          have hnat' : Ideal.absNorm (Ideal.span {1 + ωK}) = (1 - d₀).natAbs := by omega
          rw [hnat', hnorm_val.1, Int.natAbs_mul]; norm_num
        · rw [hp2]
          exact (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h ↦ by
            obtain ⟨r, hr⟩ := hnorm_val.2; obtain ⟨s, hs⟩ := h; omega)).symm
        · have hconj : conjOK (1 + ωK) = (2 : 𝓞 K) - (1 + ωK) := by
            apply Subtype.ext
            change (⟨((⟨(1 : ℚ), 0⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) + ⟨0, 1 / 2⟩).re,
              -((⟨(1 : ℚ), 0⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) + ⟨0, 1 / 2⟩).im⟩ :
                QuadraticAlgebra ℚ (D : ℚ) 0) =
              ⟨(2 : ℚ), 0⟩ - (⟨(1 : ℚ), 0⟩ + ⟨0, 1 / 2⟩)
            apply QuadraticAlgebra.ext <;>
              simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
                QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub] <;> norm_num
          rw [hconj, hp2]
          exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span (by norm_cast)))
            (Ideal.mem_sup_right (Ideal.subset_span rfl))
    · -- Odd prime `p ≠ 2`: take `πK = δK = ⟨0, 1⟩`!
      have hp_odd : Odd p := hp.odd_of_ne_two hp2
      have hδ_int : IsIntegral ℤ (⟨0, 1⟩ : K) := by
        rw [mem_O_K_iff_exists_int hD_neg hD_fund]
        refine ⟨-D, 2, ?_⟩
        ext
        · simp [omegaD, QuadraticAlgebra.re_intCast,
            QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; ring
        · simp [omegaD, QuadraticAlgebra.im_intCast,
            QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
      let δK : 𝓞 K := ⟨⟨0, 1⟩, hδ_int⟩
      have hδ_sq : δK * δK = (D : 𝓞 K) := by
        apply Subtype.ext; change (⟨0, 1⟩ : K) * ⟨0, 1⟩ = (D : K)
        dsimp only [K]; ext <;> simp [QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]
      have hδ_not_span : δK ∉ Ideal.span {(p : 𝓞 K)} := by
        intro hmem
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
        obtain ⟨x, y, hxy⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund (r : K)).mp
          (NumberField.RingOfIntegers.isIntegral r).algebraMap
        have him := congrArg QuadraticAlgebra.im (congrArg (fun z : 𝓞 K ↦ (z : K)) hr)
        change (⟨0, 1⟩ : K).im = ((p : K) * (r : K)).im at him
        rw [hxy] at him
        dsimp only [K] at him
        simp [omegaD, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
          QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast] at him
        have hpy : (p : ℤ) * y = 2 := by
          exact_mod_cast (by push_cast; linarith : (((p : ℤ) * y : ℤ) : ℚ) = ((2 : ℤ) : ℚ))
        have hp_dvd_2 : p ∣ 2 := Int.natCast_dvd_natCast.mp ⟨y, hpy.symm⟩
        rcases (Nat.dvd_prime Nat.prime_two).mp hp_dvd_2 with h1 | h2
        · exact hp.ne_one h1
        · exact hp2 h2
      have hp2_ndvd_D : ¬ (p * p ∣ D.natAbs) := by
        intro hp2D
        rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨_, hsf⟩ | ⟨hmod, hsf, _⟩
        · have hsfN : Squarefree D.natAbs := Int.squarefree_natAbs.mpr hsf
          exact hp.ne_one (Nat.isUnit_iff.mp (hsfN p hp2D))
        · have hsfN : Squarefree (D / 4).natAbs := Int.squarefree_natAbs.mpr hsf
          have h4D : 4 ∣ D.natAbs := Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero hmod)
          have hcop : Nat.Coprime (p * p) 4 :=
            (Nat.Coprime.mul_left ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
              ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)).pow_right 2
          have hdiv : (D / 4).natAbs = D.natAbs / 4 := by omega
          rw [hdiv] at hsfN
          obtain ⟨k, hk⟩ := h4D
          have hp2_4 : p * p ∣ D.natAbs / 4 := by
            rw [hk, Nat.mul_div_cancel_left k (by decide : 0 < 4)]
            exact hcop.dvd_of_dvd_mul_left (hk ▸ hp2D)
          exact hp.ne_one (Nat.isUnit_iff.mp (hsfN p hp2_4))
      obtain ⟨k, hk⟩ := hp_dvd_D
      have hcop_k : Nat.Coprime k p := by
        refine (hp.coprime_iff_not_dvd.mpr fun hpk ↦ ?_).symm
        obtain ⟨r, rfl⟩ := hpk
        exact hp2_ndvd_D ⟨r, by rw [hk]; ring⟩
      have hDz : (p : ℤ) ∣ D := Int.natCast_dvd.mpr ⟨k, hk⟩
      obtain ⟨kz, hkz⟩ := hDz
      refine ⟨δK, hδ_not_span, ⟨(kz : 𝓞 K), by
          have hD_cast : (D : 𝓞 K) = (p : 𝓞 K) * (kz : 𝓞 K) := by
            have : (D : ℤ) = (p : ℤ) * kz := hkz
            exact_mod_cast this
          exact hδ_sq.trans hD_cast⟩,
        ⟨k, ?_, hcop_k⟩, ?_⟩
      · have hnorm := absNorm_span_singleton_eq_norm_K hD_neg δK
        have hval : (δK.1.re ^ 2 - (D : ℚ) * δK.1.im ^ 2) = (D.natAbs : ℚ) := by
          change (0 : ℚ) ^ 2 - (D : ℚ) * 1 ^ 2 = (D.natAbs : ℚ)
          have h1 : (-D : ℤ) = (D.natAbs : ℤ) := (Int.ofNat_natAbs_of_nonpos hD_neg.le).symm
          have h2 : ((-D : ℤ) : ℚ) = ((D.natAbs : ℤ) : ℚ) := by rw [h1]
          rw [Int.cast_neg, Int.cast_natCast] at h2; linarith
        rw [hval] at hnorm
        have hnat : Ideal.absNorm (Ideal.span {δK}) = D.natAbs := by exact_mod_cast hnorm
        rw [hnat, hk]
      · have hconj : conjOK δK = -δK := by
          apply Subtype.ext; change (⟨δK.1.re, -δK.1.im⟩ : K) = -δK.1
          dsimp only [K]; ext <;> simp [δK]
        rw [hconj]
        exact Ideal.mem_sup_right (Submodule.neg_mem _ (Ideal.subset_span rfl))
  -- Now finish uniformly for ALL `p` using `πK`!
  obtain ⟨πK, hπ_not_span, ⟨u, hπ_sq⟩, ⟨m₀, hπ_norm, hm₀_cop⟩, hconj_π⟩ := hπ_ex
  have hnorm_p : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ 2 := by
    rw [Ideal.absNorm_span_singleton]
    have hpeq : (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by norm_cast
    rw [hpeq, Algebra.norm_algebraMap]
    have hfin : Module.finrank ℤ (𝓞 K) = 2 := by
      have := NumberField.RingOfIntegers.rank K
      rw [QuadraticAlgebra.finrank_eq_two] at this; exact_mod_cast this
    rw [hfin]; simp
  have hp_span_ne_bot : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
    intro h; rw [h, Ideal.absNorm_bot] at hnorm_p; exact pow_ne_zero 2 hp.ne_zero hnorm_p.symm
  have hp_span_ne_top : Ideal.span {(p : 𝓞 K)} ≠ ⊤ := by
    intro h; rw [h, Ideal.absNorm_top] at hnorm_p; nlinarith [hp.two_le]
  obtain ⟨𝔭, h𝔭_max, h𝔭_le⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 K)}) hp_span_ne_top
  have h𝔭_prime : 𝔭.IsPrime := h𝔭_max.isPrime
  have h𝔭_ne : 𝔭 ≠ ⊥ := fun h ↦ hp_span_ne_bot (le_bot_iff.mp (h ▸ h𝔭_le))
  obtain ⟨𝔮, h𝔮⟩ := Ideal.dvd_iff_le.mpr h𝔭_le
  have hprod_norm : Ideal.absNorm 𝔭 * Ideal.absNorm 𝔮 = p ^ 2 := by
    have := congrArg Ideal.absNorm h𝔮; rw [map_mul, hnorm_p] at this; exact this.symm
  have hπ_mem_𝔭 : πK ∈ 𝔭 := by
    have hsq : πK * πK ∈ 𝔭 := by
      rw [hπ_sq]; exact 𝔭.mul_mem_right u (h𝔭_le (Ideal.subset_span rfl))
    rcases h𝔭_prime.mem_or_mem hsq with h | h <;> exact h
  have h𝔭_norm : Ideal.absNorm 𝔭 = p := by
    rcases (Nat.dvd_prime_pow hp).mp ⟨Ideal.absNorm 𝔮, hprod_norm.symm⟩ with ⟨k, hk_le, hk_eq⟩
    have hk_ne0 : k ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hk_eq
      exact h𝔭_max.ne_top (Ideal.absNorm_eq_one_iff.mp hk_eq)
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · simpa using hk_eq
    · exfalso
      have h𝔮1 : Ideal.absNorm 𝔮 = 1 := by rw [hk_eq] at hprod_norm; nlinarith [hp.two_le]
      rw [Ideal.absNorm_eq_one_iff.mp h𝔮1, Ideal.mul_top] at h𝔮
      exact hπ_not_span (h𝔮 ▸ hπ_mem_𝔭)
  have h𝔭_eq_sum : Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {πK} = 𝔭 := by
    have hle : Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {πK} ≤ 𝔭 :=
      sup_le h𝔭_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπ_mem_𝔭))
    obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr hle
    obtain ⟨M, hM⟩ := Ideal.dvd_iff_le.mpr (le_sup_left : Ideal.span {(p : 𝓞 K)} ≤ Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {πK})
    have hm1 := congrArg Ideal.absNorm hL; rw [map_mul, h𝔭_norm] at hm1
    have hm2 := congrArg Ideal.absNorm hM; rw [map_mul, hnorm_p] at hm2
    have hsum_ne_top : Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {πK} ≠ ⊤ := fun ht ↦ h𝔭_max.ne_top (top_le_iff.mp (ht ▸ hle))
    have hsum_ne_bot : Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {πK} ≠ ⊥ := fun hb ↦
      hp_span_ne_bot (le_bot_iff.mp (hb ▸ le_sup_left))
    have hsum_gt1 : 1 < Ideal.absNorm (Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {πK}) := by
      by_contra h1
      have hpos : 0 < Ideal.absNorm (Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {πK}) :=
        Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hsum_ne_bot)
      exact hsum_ne_top (Ideal.absNorm_eq_one_iff.mp (by omega))
    have hnot_p : Ideal.span {(p : 𝓞 K)} < Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {πK} :=
      lt_of_le_of_ne le_sup_left (fun heq ↦ hπ_not_span (heq ▸ Ideal.mem_sup_right (Ideal.subset_span rfl)))
    have hL1 : Ideal.absNorm L = 1 := by
      have h1 : Ideal.absNorm (Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {πK}) ∣ p ^ 2 := ⟨Ideal.absNorm M, hm2⟩
      have h3 : Ideal.absNorm (Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {πK}) ≠ p ^ 2 := by
        intro heq
        have hM1 : Ideal.absNorm M = 1 := by rw [heq] at hm2; nlinarith [hp.two_le]
        rw [Ideal.absNorm_eq_one_iff.mp hM1, Ideal.mul_top] at hM
        exact hnot_p.ne hM
      rcases (Nat.dvd_prime_pow hp).mp h1 with ⟨r, hr_le, hr_eq⟩
      have hr1 : r = 1 := by
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
        · rw [pow_zero] at hr_eq; omega
        · rfl
        · exact absurd hr_eq h3
      rw [hr1, pow_one] at hr_eq
      rw [hr_eq] at hm1; nlinarith [hp.two_le]
    rw [Ideal.absNorm_eq_one_iff.mp hL1, Ideal.mul_top] at hL
    exact hL
  have hconj_𝔭 : conjIdeal 𝔭 = 𝔭 := by
    have hle : conjIdeal 𝔭 ≤ 𝔭 := by
      rw [← h𝔭_eq_sum]
      refine Ideal.map_le_iff_le_comap.mpr (sup_le ?_ ?_)
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        show conjOK (p : 𝓞 K) ∈ Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {πK}
        rw [map_natCast]; exact Ideal.mem_sup_left (Ideal.subset_span rfl)
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        exact hconj_π
    have hne_top : conjIdeal 𝔭 ≠ ⊤ := by
      intro ht
      have h1 : 𝔭 = conjIdeal (conjIdeal 𝔭) := by
        ext x; rw [mem_conjIdeal_iff, mem_conjIdeal_iff, conjOK_invol]
      rw [ht] at h1
      have : (1 : 𝓞 K) ∈ 𝔭 := by rw [h1, mem_conjIdeal_iff]; trivial
      exact h𝔭_max.ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 this isUnit_one)
    have hconj_le : 𝔭 ≤ conjIdeal 𝔭 := by
      intro x hx
      rw [mem_conjIdeal_iff]
      have h1 : conjOK x ∈ conjIdeal 𝔭 := by
        rw [mem_conjIdeal_iff, conjOK_invol]; exact hx
      exact hle h1
    exact le_antisymm hle hconj_le
  have h𝔭_sq : 𝔭 * 𝔭 = Ideal.span {(p : 𝓞 K)} := by
    have hle : 𝔭 * 𝔭 ≤ Ideal.span {(p : 𝓞 K)} := by
      rw [← h𝔭_eq_sum, Ideal.mul_sup, Ideal.sup_mul, Ideal.sup_mul]
      refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
      · exact Ideal.mul_le_right
      · exact Ideal.mul_le_right
      · exact Ideal.mul_le_left
      · rw [Ideal.span_singleton_mul_span_singleton, hπ_sq, Ideal.span_le, Set.singleton_subset_iff]
        exact Ideal.mul_mem_right u _ (Ideal.subset_span rfl)
    obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr hle
    have hm := congrArg Ideal.absNorm hL
    rw [map_mul, map_mul, h𝔭_norm, hnorm_p] at hm
    have hL1 : Ideal.absNorm L = 1 := by nlinarith [hp.two_le]
    rw [Ideal.absNorm_eq_one_iff.mp hL1, Ideal.mul_top] at hL
    exact hL
  obtain ⟨J₀, hJ₀⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπ_mem_𝔭))
  have hJ₀_norm : Ideal.absNorm J₀ = m₀ := by
    have hm := congrArg Ideal.absNorm hJ₀
    rw [map_mul, hπ_norm, h𝔭_norm] at hm
    exact mul_left_cancel₀ hp.ne_zero hm.symm
  have hJ₀_ne : J₀ ≠ ⊥ := by
    intro hb; rw [hb, Ideal.absNorm_bot] at hJ₀_norm
    have hm0 : m₀ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hπ_norm
      have hπ0 : Ideal.span {πK} = ⊥ := Ideal.absNorm_eq_zero_iff.mp hπ_norm
      have : πK = 0 := Ideal.span_singleton_eq_bot.mp hπ0
      exact hπ_not_span (this ▸ Ideal.zero_mem _)
    exact hm0 hJ₀_norm.symm
  let 𝔭₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨𝔭, mem_nonZeroDivisors_of_ne_zero h𝔭_ne⟩
  let J₀' : nonZeroDivisors (Ideal (𝓞 K)) := ⟨J₀, mem_nonZeroDivisors_of_ne_zero hJ₀_ne⟩
  have hcls_eq : ClassGroup.mk0 J₀' = ClassGroup.mk0 𝔭₀ := by
    have h1 : ClassGroup.mk0 𝔭₀ * ClassGroup.mk0 J₀' = 1 := by
      rw [← map_mul, ClassGroup.mk0_eq_one_iff]; exact ⟨πK, hJ₀.symm⟩
    have h2 : ClassGroup.mk0 𝔭₀ * ClassGroup.mk0 𝔭₀ = 1 := by
      rw [← map_mul, ClassGroup.mk0_eq_one_iff]; exact ⟨(p : 𝓞 K), h𝔭_sq⟩
    exact mul_left_cancel (h1.trans h2.symm)
  exact ⟨𝔭₀, J₀', h𝔭_prime, h𝔭_norm, h𝔭_sq, hconj_𝔭, hJ₀_norm ▸ hm₀_cop, hcls_eq⟩

private lemma coprime_rep_of_classGroup11 {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund)
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    ∃ I : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))),
      ClassGroup.mk0 I = A ∧ Nat.Coprime (Ideal.absNorm I.1) (GrossTraceLocal.primeOfPrimeDiscr P) := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hP_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  have hp : (GrossTraceLocal.primeOfPrimeDiscr P).Prime := GrossTraceLocal.primeOfPrimeDiscr_prime hP_pd
  set p := GrossTraceLocal.primeOfPrimeDiscr P
  obtain ⟨𝔭, J₀, h𝔭_prime, h𝔭_norm, h𝔭_sq, _, hJ₀_cop, hcls_eq⟩ := ramifiedPrimeOfDvd11 hD_neg hD_fund hP
  have h𝔭_ne : 𝔭.1 ≠ ⊥ := nonZeroDivisors.ne_zero 𝔭.2
  have h𝔭_dvd_of_norm : ∀ (L : Ideal (𝓞 K)), L ≠ ⊥ → p ∣ Ideal.absNorm L → 𝔭.1 ∣ L := by
    intro L hL_ne hpL
    have hprod : (UniqueFactorizationMonoid.normalizedFactors L).prod = L := by
      obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hL_ne
      have hu1 : u = 1 := Subsingleton.elim u 1
      simpa [hu1] using hu
    have hnp : Ideal.absNorm L =
        ((UniqueFactorizationMonoid.normalizedFactors L).map Ideal.absNorm).prod := by
      conv_lhs => rw [← hprod, map_multiset_prod]
    rw [hnp] at hpL
    have hmult : ∀ M : Multiset (Ideal (𝓞 K)), p ∣ (M.map Ideal.absNorm).prod →
        ∃ 𝔮 ∈ M, p ∣ Ideal.absNorm 𝔮 := by
      intro M hM
      induction M using Multiset.induction with
      | empty => simp at hM; exact absurd hM hp.ne_one
      | @cons a M ihM =>
        rw [Multiset.map_cons, Multiset.prod_cons] at hM
        rcases hp.dvd_mul.mp hM with ha | hM'
        · exact ⟨a, Multiset.mem_cons_self a M, ha⟩
        · obtain ⟨𝔮, h𝔮, hpq⟩ := ihM hM'; exact ⟨𝔮, Multiset.mem_cons_of_mem h𝔮, hpq⟩
    obtain ⟨𝔮, h𝔮_mem, hpq⟩ := hmult _ hpL
    have h𝔮_prime : 𝔮.IsPrime := Ideal.isPrime_of_prime
      (UniqueFactorizationMonoid.prime_of_normalized_factor 𝔮 h𝔮_mem)
    have h𝔮_ne : 𝔮 ≠ ⊥ := (UniqueFactorizationMonoid.prime_of_normalized_factor 𝔮 h𝔮_mem).ne_zero
    have hp_mem_𝔮 : (p : 𝓞 K) ∈ 𝔮 := by
      have : Fact p.Prime := ⟨hp⟩
      have hcard : p ∣ Nat.card (𝓞 K ⧸ 𝔮) := by rw [← Ideal.absNorm_eq_natCard]; exact hpq
      have h𝔮_pos : Ideal.absNorm 𝔮 ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp h𝔮_ne
      have : Finite (𝓞 K ⧸ 𝔮) := Nat.finite_of_card_ne_zero (by rw [← Ideal.absNorm_eq_natCard]; exact h𝔮_pos)
      have := Fintype.ofFinite (𝓞 K ⧸ 𝔮)
      rw [Nat.card_eq_fintype_card] at hcard
      obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card (G := 𝓞 K ⧸ 𝔮) p hcard
      have hx0 : x ≠ 0 := by intro h0; subst h0; simp only [addOrderOf_zero] at hx; exact hp.ne_one hx.symm
      have hpx : (p : 𝓞 K ⧸ 𝔮) * x = 0 := by
        rw [show (p : 𝓞 K ⧸ 𝔮) * x = p • x by rw [nsmul_eq_mul],
          ← addOrderOf_dvd_iff_nsmul_eq_zero, hx]
      have : IsDomain (𝓞 K ⧸ 𝔮) := Ideal.Quotient.isDomain 𝔮
      rcases mul_eq_zero.mp hpx with hp0 | hx0'
      · exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_natCast]; exact hp0)
      · exact absurd hx0' hx0
    have hle : 𝔭.1 * 𝔭.1 ≤ 𝔮 := by rw [h𝔭_sq]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem_𝔮)
    have h𝔭_le : 𝔭.1 ≤ 𝔮 := by rcases h𝔮_prime.mul_le.mp hle with h | h <;> exact h
    have h𝔭_eq : 𝔭.1 = 𝔮 := (h𝔭_prime.isMaximal h𝔭_ne).eq_of_le h𝔮_prime.ne_top h𝔭_le
    rw [h𝔭_eq]
    exact UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h𝔮_mem
  suffices h : ∀ (m : ℕ) (I : nonZeroDivisors (Ideal (𝓞 K))),
      Ideal.absNorm I.1 = m → ClassGroup.mk0 I = A →
      ∃ L : nonZeroDivisors (Ideal (𝓞 K)), ClassGroup.mk0 L = A ∧ Nat.Coprime (Ideal.absNorm L.1) p by
    obtain ⟨I₀, hI₀⟩ := ClassGroup.mk0_surjective A
    exact h (Ideal.absNorm I₀.1) I₀ rfl hI₀
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro I hm hIA
    by_cases hpdvd : p ∣ Ideal.absNorm I.1
    · have hI_ne : I.1 ≠ ⊥ := nonZeroDivisors.ne_zero I.2
      obtain ⟨I', hI'⟩ := h𝔭_dvd_of_norm I.1 hI_ne hpdvd
      have hI'_ne : I' ≠ ⊥ := fun hb ↦ hI_ne (by rw [hI', hb, Ideal.mul_bot])
      let I'₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨I', mem_nonZeroDivisors_of_ne_zero hI'_ne⟩
      have hI'_norm_mul : Ideal.absNorm I.1 = p * Ideal.absNorm I' := by
        rw [hI', map_mul, h𝔭_norm]
      by_cases hp_dvd' : p ∣ Ideal.absNorm I'
      · obtain ⟨I'', hI''⟩ := h𝔭_dvd_of_norm I' hI'_ne hp_dvd'
        have hI''_ne : I'' ≠ ⊥ := fun hb ↦ hI'_ne (by rw [hI'', hb, Ideal.mul_bot])
        let I''₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨I'', mem_nonZeroDivisors_of_ne_zero hI''_ne⟩
        have hI''_norm_mul : Ideal.absNorm I' = p * Ideal.absNorm I'' := by
          rw [hI'', map_mul, h𝔭_norm]
        have hI''_lt : Ideal.absNorm I'' < m := by
          have hpos : 0 < Ideal.absNorm I'' := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI''_ne)
          rw [hm] at hI'_norm_mul; nlinarith [hp.two_le]
        have hI''_cls : ClassGroup.mk0 I''₀ = A := by
          have h1 : I = 𝔭 * 𝔭 * I''₀ := Subtype.ext (by change I.1 = 𝔭.1 * 𝔭.1 * I''; rw [hI', hI'', mul_assoc])
          have h2 : ClassGroup.mk0 (𝔭 * 𝔭) = 1 := by
            rw [ClassGroup.mk0_eq_one_iff]; exact ⟨(p : 𝓞 K), h𝔭_sq⟩
          rw [← hIA, h1, map_mul, h2, one_mul]
        exact ih (Ideal.absNorm I'') hI''_lt I''₀ rfl hI''_cls
      · refine ⟨J₀ * I'₀, ?_, ?_⟩
        · rw [map_mul, hcls_eq, ← map_mul]
          have : 𝔭 * I'₀ = I := Subtype.ext hI'.symm
          rw [this, hIA]
        · change Nat.Coprime (Ideal.absNorm (J₀.1 * I')) p
          rw [map_mul]
          exact hJ₀_cop.mul_left (hp.coprime_iff_not_dvd.mpr hp_dvd').symm
    · exact ⟨I, hIA, (hp.coprime_iff_not_dvd.mpr hpdvd).symm⟩

private lemma hensel_sq_add_fifteen : ∀ K : ℕ, ∃ t : ℤ, Odd t ∧ (2 : ℤ) ^ K ∣ t ^ 2 + 15 := by
  intro K
  induction K with
  | zero => exact ⟨1, ⟨0, by omega⟩, by norm_num⟩
  | succ k ih =>
    obtain ⟨t, ht_odd, ⟨q, hq⟩⟩ := ih
    by_cases hk : k ≤ 3
    · refine ⟨7, ⟨3, by omega⟩, ?_⟩
      have h64 : (2 : ℤ) ^ (k + 1) ∣ 64 := by
        have : k + 1 ≤ 4 := by omega
        exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : k + 1 ≤ 6)) (by norm_num)
      simpa using h64
    · by_cases hq_even : (2 : ℤ) ∣ q
      · obtain ⟨q', rfl⟩ := hq_even
        exact ⟨t, ht_odd, ⟨q', by rw [pow_succ]; linear_combination hq⟩⟩
      · refine ⟨t + (2 : ℤ) ^ (k - 1), ?_, ?_⟩
        · obtain ⟨r, rfl⟩ := ht_odd
          have h2dvd : (2 : ℤ) ∣ (2 : ℤ) ^ (k - 1) := dvd_pow_self (2 : ℤ) (by omega)
          obtain ⟨s, hs⟩ := h2dvd
          exact ⟨r + s, by omega⟩
        · have hk2 : k + 1 ≤ (k - 1) * 2 := by omega
          have h2sq : (2 : ℤ) ^ (k + 1) ∣ ((2 : ℤ) ^ (k - 1)) ^ 2 := by
            rw [← pow_mul]; exact pow_dvd_pow 2 hk2
          obtain ⟨u, hu⟩ := h2sq
          obtain ⟨r, rfl⟩ := ht_odd
          have hq1 : (2 : ℤ) ∣ q + 1 := by
            have := Int.emod_two_eq_zero_or_one q
            rcases this with h0 | h1
            · exact absurd (Int.dvd_of_emod_eq_zero h0) hq_even
            · exact ⟨(q + 1) / 2, by omega⟩
          obtain ⟨q', hq'⟩ := hq1
          refine ⟨q' + r + u, ?_⟩
          have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ]; ring
          have hpow2 : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
            have hk1 : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk1, pow_succ]
            ring
          have hcalc : (2 * r + 1 + (2 : ℤ) ^ (k - 1)) ^ 2 + 15 =
              ((2 * r + 1) ^ 2 + 15) + (2 * r + 1) * (2 * (2 : ℤ) ^ (k - 1)) + ((2 : ℤ) ^ (k - 1)) ^ 2 := by ring
          rw [hcalc, hq, ← hpow2, hu, hpow]
          have : (2 : ℤ) ^ k * q + (2 * r + 1) * (2 : ℤ) ^ k = (2 : ℤ) ^ k * (q + 1 + 2 * r) := by ring
          rw [this, hq']; ring

private lemma even_genus_dvd64_congr {P D' a A₀ A₁ A₂ A₃ : ℤ}
    (hP : P = -4 ∨ P = 8 ∨ P = -8) (hD' : D' % 4 = 1) (ha : Odd a)
    (hprim : ¬ ((2 : ℤ) ∣ A₀ ∧ (2 : ℤ) ∣ A₁ ∧ (2 : ℤ) ∣ A₂ ∧ (2 : ℤ) ∣ A₃))
    (hdvd : (64 : ℤ) ∣ A₀ ^ 2 - P * D' * A₁ ^ 2 + a * A₂ ^ 2 - P * D' * a * A₃ ^ 2) :
    (P = -4 → a % 4 = 3) ∧
    (P = 8 → a % 8 = 1 ∨ a % 8 = 7) ∧
    (P = -8 → a % 8 = 5 ∨ a % 8 = 7) := by
  have hsq4 : ∀ x : ℤ, ((2 : ℤ) ∣ x ∧ x ^ 2 % 4 = 0) ∨ (¬ (2 : ℤ) ∣ x ∧ x ^ 2 % 4 = 1) := fun x ↦ by
    set q := x / 2
    have hq : x = 2 * q + x % 2 := by omega
    have hmod : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · left; refine ⟨⟨q, by omega⟩, ?_⟩
      have : x ^ 2 = 4 * q ^ 2 := by rw [hq, h0]; ring
      omega
    · right; refine ⟨by omega, ?_⟩
      have : x ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [hq, h1]; ring
      omega
  have hsq8 : ∀ x : ℤ, ((2 : ℤ) ∣ x ∧ (x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 4)) ∨
      (¬ (2 : ℤ) ∣ x ∧ x ^ 2 % 8 = 1) := fun x ↦ by
    set q := x / 4
    have hq : x = 4 * q + x % 4 := by omega
    have hmod : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · left; refine ⟨⟨2 * q, by omega⟩, Or.inl ?_⟩
      have : x ^ 2 = 8 * (2 * q ^ 2) := by rw [hq, h0]; ring
      omega
    · right; refine ⟨by omega, ?_⟩
      have : x ^ 2 = 8 * (2 * q ^ 2 + q) + 1 := by rw [hq, h1]; ring
      omega
    · left; refine ⟨⟨2 * q + 1, by omega⟩, Or.inr ?_⟩
      have : x ^ 2 = 8 * (2 * q ^ 2 + 2 * q) + 4 := by rw [hq, h2]; ring
      omega
    · right; refine ⟨by omega, ?_⟩
      have : x ^ 2 = 8 * (2 * q ^ 2 + 3 * q + 1) + 1 := by rw [hq, h3]; ring
      omega
  obtain ⟨k64, hk64⟩ := hdvd
  obtain ⟨ra, hra⟩ := ha
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    by_contra hne
    have ha4 : a % 4 = 1 := by omega
    have h4 : (4 : ℤ) ∣ A₀ ^ 2 + a * A₂ ^ 2 := ⟨16 * k64 - D' * A₁ ^ 2 - D' * a * A₃ ^ 2, by linarith⟩
    have h02 : (2 : ℤ) ∣ A₀ ∧ (2 : ℤ) ∣ A₂ := by
      rcases hsq4 A₀ with ⟨h0, hs0⟩ | ⟨_, hs0⟩ <;> rcases hsq4 A₂ with ⟨h2, hs2⟩ | ⟨_, hs2⟩
      · exact ⟨h0, h2⟩
      · exfalso; obtain ⟨q, hq⟩ := h4
        have hm : (a * A₂ ^ 2) % 4 = 1 := by rw [Int.mul_emod, ha4, hs2]; norm_num
        omega
      · exfalso; obtain ⟨q, hq⟩ := h4
        have hm : (a * A₂ ^ 2) % 4 = 0 := by rw [Int.mul_emod, ha4, hs2]; norm_num
        omega
      · exfalso; obtain ⟨q, hq⟩ := h4
        have hm : (a * A₂ ^ 2) % 4 = 1 := by rw [Int.mul_emod, ha4, hs2]; norm_num
        omega
    obtain ⟨a₀, rfl⟩ := h02.1; obtain ⟨a₂, rfl⟩ := h02.2
    have h16 : a₀ ^ 2 + D' * A₁ ^ 2 + a * a₂ ^ 2 + D' * a * A₃ ^ 2 = 16 * k64 := by linarith
    have h13_not : ¬ ((2 : ℤ) ∣ A₁ ∧ (2 : ℤ) ∣ A₃) := fun ⟨h1, h3⟩ ↦ hprim ⟨⟨a₀, rfl⟩, h1, ⟨a₂, rfl⟩, h3⟩
    have hmDa4 : (D' * a) % 4 = 1 := by rw [Int.mul_emod, hD', ha4]; norm_num
    have hall_odd : ¬ (2 : ℤ) ∣ a₀ ∧ ¬ (2 : ℤ) ∣ A₁ ∧ ¬ (2 : ℤ) ∣ a₂ ∧ ¬ (2 : ℤ) ∣ A₃ := by
      rcases hsq4 a₀ with ⟨h0, hs0⟩ | ⟨h0, hs0⟩ <;>
        rcases hsq4 A₁ with ⟨h1, hs1⟩ | ⟨h1, hs1⟩ <;>
        rcases hsq4 a₂ with ⟨h2, hs2⟩ | ⟨h2, hs2⟩ <;>
        rcases hsq4 A₃ with ⟨h3, hs3⟩ | ⟨h3, hs3⟩
      · exact absurd ⟨h1, h3⟩ h13_not
      all_goals try exact ⟨h0, h1, h2, h3⟩
      all_goals (
        have hm1 : (D' * A₁ ^ 2) % 4 = A₁ ^ 2 % 4 := by rw [Int.mul_emod, hD', hs1]; omega
        have hm2 : (a * a₂ ^ 2) % 4 = a₂ ^ 2 % 4 := by rw [Int.mul_emod, ha4, hs2]; omega
        have hm3 : (D' * a * A₃ ^ 2) % 4 = A₃ ^ 2 % 4 := by rw [Int.mul_emod, hmDa4, hs3]; omega
        omega)
    have hs0 := (hsq8 a₀).resolve_left (fun h ↦ hall_odd.1 h.1) |>.2
    have hs1 := (hsq8 A₁).resolve_left (fun h ↦ hall_odd.2.1 h.1) |>.2
    have hs2 := (hsq8 a₂).resolve_left (fun h ↦ hall_odd.2.2.1 h.1) |>.2
    have hs3 := (hsq8 A₃).resolve_left (fun h ↦ hall_odd.2.2.2 h.1) |>.2
    have hD8 : D' % 8 = 1 ∨ D' % 8 = 5 := by omega
    have ha8 : a % 8 = 1 ∨ a % 8 = 5 := by omega
    rcases hD8 with hD8 | hD8 <;> rcases ha8 with ha8 | ha8 <;> (
      have hm1 : (D' * A₁ ^ 2) % 8 = (D' % 8) := by rw [Int.mul_emod, hD8, hs1]; omega
      have hm2 : (a * a₂ ^ 2) % 8 = (a % 8) := by rw [Int.mul_emod, ha8, hs2]; omega
      have hmDa8 : (D' * a) % 8 = (D' % 8 * (a % 8)) % 8 := Int.mul_emod _ _ _
      rw [hD8, ha8] at hmDa8
      have hm3 : (D' * a * A₃ ^ 2) % 8 = (D' * a) % 8 := by rw [Int.mul_emod, hmDa8, hs3]; omega
      omega)
  · rintro rfl
    by_contra hne
    have ha8 : a % 8 = 3 ∨ a % 8 = 5 := by omega
    have h8 : (8 : ℤ) ∣ A₀ ^ 2 + a * A₂ ^ 2 := ⟨8 * k64 + D' * A₁ ^ 2 + D' * a * A₃ ^ 2, by linarith⟩
    have h02 : (2 : ℤ) ∣ A₀ ∧ (2 : ℤ) ∣ A₂ := by
      obtain ⟨q, hq⟩ := h8
      rcases hsq8 A₀ with ⟨h0, hs0⟩ | ⟨_, hs0⟩ <;> rcases hsq8 A₂ with ⟨h2, hs2⟩ | ⟨_, hs2⟩
      · exact ⟨h0, h2⟩
      · rcases hs0 with hs0 | hs0 <;> rcases ha8 with ha8 | ha8 <;>
          (have hm : (a * A₂ ^ 2) % 8 = a % 8 := by rw [Int.mul_emod, ha8, hs2]; omega
           omega)
      · rcases hs2 with hs2 | hs2 <;> rcases ha8 with ha8 | ha8 <;>
          (have hm : (a * A₂ ^ 2) % 8 = (a % 8 * (A₂ ^ 2 % 8)) % 8 := Int.mul_emod _ _ _
           rw [ha8, hs2] at hm; omega)
      · rcases ha8 with ha8 | ha8 <;>
          (have hm : (a * A₂ ^ 2) % 8 = a % 8 := by rw [Int.mul_emod, ha8, hs2]; omega
           omega)
    obtain ⟨a₀, rfl⟩ := h02.1; obtain ⟨a₂, rfl⟩ := h02.2
    have h16 : a₀ ^ 2 - 2 * D' * A₁ ^ 2 + a * a₂ ^ 2 - 2 * D' * a * A₃ ^ 2 = 16 * k64 := by linarith
    have h13_not : ¬ ((2 : ℤ) ∣ A₁ ∧ (2 : ℤ) ∣ A₃) := fun ⟨h1, h3⟩ ↦ hprim ⟨⟨a₀, rfl⟩, h1, ⟨a₂, rfl⟩, h3⟩
    rcases hsq8 a₀ with ⟨⟨b₀, rfl⟩, _⟩ | ⟨ha0_odd, hs0⟩
    · have hb2 : (2 : ℤ) ∣ a₂ := by
        rcases hsq4 a₂ with ⟨h2, _⟩ | ⟨_, hs2⟩
        · exact h2
        · exfalso
          have h2a : a % 2 = 1 := by omega
          have h2a2 : a₂ ^ 2 % 2 = 1 := by omega
          have hm : (a * a₂ ^ 2) % 2 = 1 := by rw [Int.mul_emod, h2a, h2a2]; norm_num
          have h2ev : a * a₂ ^ 2 = 2 * (8 * k64 - 2 * b₀ ^ 2 + D' * A₁ ^ 2 + D' * a * A₃ ^ 2) := by linarith
          omega
      obtain ⟨b₂, rfl⟩ := hb2
      have h13_odd : ¬ (2 : ℤ) ∣ A₁ ∧ ¬ (2 : ℤ) ∣ A₃ := by
        have h2D4 : (2 * D') % 4 = 2 := by rw [Int.mul_emod, hD']; norm_num
        have h2Da4 : (2 * D' * a) % 4 = 2 := by
          rw [Int.mul_emod, h2D4]; rcases ha8 with ha8 | ha8 <;>
            (have : a % 4 = (a % 8) % 4 := by omega
             rw [ha8] at this; rw [this]; norm_num)
        have h4sum : 2 * D' * A₁ ^ 2 + 2 * D' * a * A₃ ^ 2 = 4 * (b₀ ^ 2 + a * b₂ ^ 2 - 4 * k64) := by linarith
        rcases hsq4 A₁ with ⟨h1, hs1⟩ | ⟨h1, hs1⟩ <;> rcases hsq4 A₃ with ⟨h3, hs3⟩ | ⟨h3, hs3⟩
        · exact absurd ⟨h1, h3⟩ h13_not
        · exfalso
          have hm1 : (2 * D' * A₁ ^ 2) % 4 = 0 := by rw [Int.mul_emod, h2D4, hs1]; norm_num
          have hm3 : (2 * D' * a * A₃ ^ 2) % 4 = 2 := by rw [Int.mul_emod, h2Da4, hs3]; norm_num
          omega
        · exfalso
          have hm1 : (2 * D' * A₁ ^ 2) % 4 = 2 := by rw [Int.mul_emod, h2D4, hs1]; norm_num
          have hm3 : (2 * D' * a * A₃ ^ 2) % 4 = 0 := by rw [Int.mul_emod, h2Da4, hs3]; norm_num
          omega
        · exact ⟨h1, h3⟩
      have hs1 := (hsq8 A₁).resolve_left (fun h ↦ h13_odd.1 h.1) |>.2
      have hs3 := (hsq8 A₃).resolve_left (fun h ↦ h13_odd.2 h.1) |>.2
      have h4_eq : 4 * (b₀ ^ 2 + a * b₂ ^ 2) - 2 * D' * (A₁ ^ 2 + a * A₃ ^ 2) = 16 * k64 := by linarith
      rcases ha8 with ha8 | ha8
      · have hmA3 : (a * A₃ ^ 2) % 8 = 3 := by rw [Int.mul_emod, ha8, hs3]; norm_num
        have hA13 : (A₁ ^ 2 + a * A₃ ^ 2) % 8 = 4 := by omega
        obtain ⟨q, hq⟩ : (8 : ℤ) ∣ A₁ ^ 2 + a * A₃ ^ 2 - 4 := Int.dvd_of_emod_eq_zero (by omega)
        have hA_eq : A₁ ^ 2 + a * A₃ ^ 2 = 8 * q + 4 := by linarith
        have hsub : b₀ ^ 2 + a * b₂ ^ 2 - 2 * D' * (2 * q + 1) = 4 * k64 := by
          rw [hA_eq] at h4_eq; linarith
        have ha4 : a % 4 = 3 := by omega
        rcases hsq4 b₀ with ⟨_, hsb0⟩ | ⟨_, hsb0⟩ <;> rcases hsq4 b₂ with ⟨_, hsb2⟩ | ⟨_, hsb2⟩ <;>
          (have hmb2 : (a * b₂ ^ 2) % 4 = (3 * (b₂ ^ 2 % 4)) % 4 := by rw [Int.mul_emod, ha4]
           rw [hsb2] at hmb2
           have hmD : (2 * D' * (2 * q + 1)) % 4 = 2 := by
             have h2D4 : (2 * D') % 4 = 2 := by rw [Int.mul_emod, hD']; norm_num
             rw [Int.mul_emod, h2D4]; omega
           omega)
      · have hmA3 : (a * A₃ ^ 2) % 8 = 5 := by rw [Int.mul_emod, ha8, hs3]; norm_num
        have hA13 : (A₁ ^ 2 + a * A₃ ^ 2) % 8 = 6 := by omega
        obtain ⟨q, hq⟩ : (8 : ℤ) ∣ A₁ ^ 2 + a * A₃ ^ 2 - 6 := Int.dvd_of_emod_eq_zero (by omega)
        have hA_eq : A₁ ^ 2 + a * A₃ ^ 2 = 8 * q + 6 := by linarith
        have hsub : b₀ ^ 2 + a * b₂ ^ 2 - D' * (4 * q + 3) = 4 * k64 := by
          rw [hA_eq] at h4_eq; linarith
        have ha4 : a % 4 = 1 := by omega
        have hmD : (D' * (4 * q + 3)) % 4 = 3 := by rw [Int.mul_emod, hD']; omega
        rcases hsq4 b₀ with ⟨_, hsb0⟩ | ⟨_, hsb0⟩ <;> rcases hsq4 b₂ with ⟨_, hsb2⟩ | ⟨_, hsb2⟩ <;>
          (have hmb2 : (a * b₂ ^ 2) % 4 = b₂ ^ 2 % 4 := by rw [Int.mul_emod, ha4, hsb2]; omega
           omega)
    · have ha2_odd : ¬ (2 : ℤ) ∣ a₂ := by
        rintro ⟨b₂, rfl⟩
        have h2ev : a₀ ^ 2 = 2 * (8 * k64 + D' * A₁ ^ 2 - 2 * a * b₂ ^ 2 + D' * a * A₃ ^ 2) := by linarith
        omega
      have hs2 := (hsq8 a₂).resolve_left (fun h ↦ ha2_odd h.1) |>.2
      have h2D : 2 * (D' * (A₁ ^ 2 + a * A₃ ^ 2)) = a₀ ^ 2 + a * a₂ ^ 2 - 16 * k64 := by linarith
      rcases ha8 with ha8 | ha8 <;>
        (have hma2 : (a * a₂ ^ 2) % 8 = a % 8 := by rw [Int.mul_emod, ha8, hs2]; omega
         have hD_val : (D' * (A₁ ^ 2 + a * A₃ ^ 2)) % 4 = (if a % 8 = 3 then 2 else 3) := by omega
         have ha4 : a % 4 = (a % 8) % 4 := by omega
         rcases hsq4 A₁ with ⟨_, hs1⟩ | ⟨_, hs1⟩ <;> rcases hsq4 A₃ with ⟨_, hs3⟩ | ⟨_, hs3⟩ <;>
          (have hm3 : (a * A₃ ^ 2) % 4 = (a % 4 * (A₃ ^ 2 % 4)) % 4 := Int.mul_emod _ _ _
           rw [ha4, ha8, hs3] at hm3
           have hmD : (D' * (A₁ ^ 2 + a * A₃ ^ 2)) % 4 = (A₁ ^ 2 + a * A₃ ^ 2) % 4 := by
             rw [Int.mul_emod, hD']; omega
           omega))
  · rintro rfl
    by_contra hne
    have ha8 : a % 8 = 1 ∨ a % 8 = 3 := by omega
    have h8 : (8 : ℤ) ∣ A₀ ^ 2 + a * A₂ ^ 2 := ⟨8 * k64 - D' * A₁ ^ 2 - D' * a * A₃ ^ 2, by linarith⟩
    have h02 : (2 : ℤ) ∣ A₀ ∧ (2 : ℤ) ∣ A₂ := by
      obtain ⟨q, hq⟩ := h8
      rcases hsq8 A₀ with ⟨h0, hs0⟩ | ⟨_, hs0⟩ <;> rcases hsq8 A₂ with ⟨h2, hs2⟩ | ⟨_, hs2⟩
      · exact ⟨h0, h2⟩
      · rcases hs0 with hs0 | hs0 <;> rcases ha8 with ha8 | ha8 <;>
          (have hm : (a * A₂ ^ 2) % 8 = a % 8 := by rw [Int.mul_emod, ha8, hs2]; omega
           omega)
      · rcases hs2 with hs2 | hs2 <;> rcases ha8 with ha8 | ha8 <;>
          (have hm : (a * A₂ ^ 2) % 8 = (a % 8 * (A₂ ^ 2 % 8)) % 8 := Int.mul_emod _ _ _
           rw [ha8, hs2] at hm; omega)
      · rcases ha8 with ha8 | ha8 <;>
          (have hm : (a * A₂ ^ 2) % 8 = a % 8 := by rw [Int.mul_emod, ha8, hs2]; omega
           omega)
    obtain ⟨a₀, rfl⟩ := h02.1; obtain ⟨a₂, rfl⟩ := h02.2
    have h16 : a₀ ^ 2 + 2 * D' * A₁ ^ 2 + a * a₂ ^ 2 + 2 * D' * a * A₃ ^ 2 = 16 * k64 := by linarith
    have h13_not : ¬ ((2 : ℤ) ∣ A₁ ∧ (2 : ℤ) ∣ A₃) := fun ⟨h1, h3⟩ ↦ hprim ⟨⟨a₀, rfl⟩, h1, ⟨a₂, rfl⟩, h3⟩
    rcases hsq8 a₀ with ⟨⟨b₀, rfl⟩, _⟩ | ⟨ha0_odd, hs0⟩
    · have hb2 : (2 : ℤ) ∣ a₂ := by
        rcases hsq4 a₂ with ⟨h2, _⟩ | ⟨_, hs2⟩
        · exact h2
        · exfalso
          have h2a : a % 2 = 1 := by omega
          have h2a2 : a₂ ^ 2 % 2 = 1 := by omega
          have hm : (a * a₂ ^ 2) % 2 = 1 := by rw [Int.mul_emod, h2a, h2a2]; norm_num
          have h2ev : a * a₂ ^ 2 = 2 * (8 * k64 - 2 * b₀ ^ 2 - D' * A₁ ^ 2 - D' * a * A₃ ^ 2) := by linarith
          omega
      obtain ⟨b₂, rfl⟩ := hb2
      have h13_odd : ¬ (2 : ℤ) ∣ A₁ ∧ ¬ (2 : ℤ) ∣ A₃ := by
        have h2D4 : (2 * D') % 4 = 2 := by rw [Int.mul_emod, hD']; norm_num
        have h2Da4 : (2 * D' * a) % 4 = 2 := by
          rw [Int.mul_emod, h2D4]; rcases ha8 with ha8 | ha8 <;>
            (have : a % 4 = (a % 8) % 4 := by omega
             rw [ha8] at this; rw [this]; norm_num)
        have h4sum : 2 * D' * A₁ ^ 2 + 2 * D' * a * A₃ ^ 2 = 4 * (4 * k64 - b₀ ^ 2 - a * b₂ ^ 2) := by linarith
        rcases hsq4 A₁ with ⟨h1, hs1⟩ | ⟨h1, hs1⟩ <;> rcases hsq4 A₃ with ⟨h3, hs3⟩ | ⟨h3, hs3⟩
        · exact absurd ⟨h1, h3⟩ h13_not
        · exfalso
          have hm1 : (2 * D' * A₁ ^ 2) % 4 = 0 := by rw [Int.mul_emod, h2D4, hs1]; norm_num
          have hm3 : (2 * D' * a * A₃ ^ 2) % 4 = 2 := by rw [Int.mul_emod, h2Da4, hs3]; norm_num
          omega
        · exfalso
          have hm1 : (2 * D' * A₁ ^ 2) % 4 = 2 := by rw [Int.mul_emod, h2D4, hs1]; norm_num
          have hm3 : (2 * D' * a * A₃ ^ 2) % 4 = 0 := by rw [Int.mul_emod, h2Da4, hs3]; norm_num
          omega
        · exact ⟨h1, h3⟩
      have hs1 := (hsq8 A₁).resolve_left (fun h ↦ h13_odd.1 h.1) |>.2
      have hs3 := (hsq8 A₃).resolve_left (fun h ↦ h13_odd.2 h.1) |>.2
      have h4_eq : 4 * (b₀ ^ 2 + a * b₂ ^ 2) + 2 * D' * (A₁ ^ 2 + a * A₃ ^ 2) = 16 * k64 := by linarith
      rcases ha8 with ha8 | ha8
      · have hmA3 : (a * A₃ ^ 2) % 8 = 1 := by rw [Int.mul_emod, ha8, hs3]; norm_num
        have hA13 : (A₁ ^ 2 + a * A₃ ^ 2) % 8 = 2 := by omega
        obtain ⟨q, hq⟩ : (8 : ℤ) ∣ A₁ ^ 2 + a * A₃ ^ 2 - 2 := Int.dvd_of_emod_eq_zero (by omega)
        have hA_eq : A₁ ^ 2 + a * A₃ ^ 2 = 8 * q + 2 := by linarith
        have hsub : b₀ ^ 2 + a * b₂ ^ 2 + D' * (4 * q + 1) = 4 * k64 := by
          rw [hA_eq] at h4_eq; linarith
        have ha4 : a % 4 = 1 := by omega
        have hmD : (D' * (4 * q + 1)) % 4 = 1 := by rw [Int.mul_emod, hD']; omega
        rcases hsq4 b₀ with ⟨_, hsb0⟩ | ⟨_, hsb0⟩ <;> rcases hsq4 b₂ with ⟨_, hsb2⟩ | ⟨_, hsb2⟩ <;>
          (have hmb2 : (a * b₂ ^ 2) % 4 = b₂ ^ 2 % 4 := by rw [Int.mul_emod, ha4, hsb2]; omega
           omega)
      · have hmA3 : (a * A₃ ^ 2) % 8 = 3 := by rw [Int.mul_emod, ha8, hs3]; norm_num
        have hA13 : (A₁ ^ 2 + a * A₃ ^ 2) % 8 = 4 := by omega
        obtain ⟨q, hq⟩ : (8 : ℤ) ∣ A₁ ^ 2 + a * A₃ ^ 2 - 4 := Int.dvd_of_emod_eq_zero (by omega)
        have hA_eq : A₁ ^ 2 + a * A₃ ^ 2 = 8 * q + 4 := by linarith
        have hsub : b₀ ^ 2 + a * b₂ ^ 2 + 2 * D' * (2 * q + 1) = 4 * k64 := by
          rw [hA_eq] at h4_eq; linarith
        have ha4 : a % 4 = 3 := by omega
        rcases hsq4 b₀ with ⟨_, hsb0⟩ | ⟨_, hsb0⟩ <;> rcases hsq4 b₂ with ⟨_, hsb2⟩ | ⟨_, hsb2⟩ <;>
          (have hmb2 : (a * b₂ ^ 2) % 4 = (3 * (b₂ ^ 2 % 4)) % 4 := by rw [Int.mul_emod, ha4]
           rw [hsb2] at hmb2
           have hmD : (2 * D' * (2 * q + 1)) % 4 = 2 := by
             have h2D4 : (2 * D') % 4 = 2 := by rw [Int.mul_emod, hD']; norm_num
             rw [Int.mul_emod, h2D4]; omega
           omega)
    · have ha2_odd : ¬ (2 : ℤ) ∣ a₂ := by
        rintro ⟨b₂, rfl⟩
        have h2ev : a₀ ^ 2 = 2 * (8 * k64 - D' * A₁ ^ 2 - 2 * a * b₂ ^ 2 - D' * a * A₃ ^ 2) := by linarith
        omega
      have hs2 := (hsq8 a₂).resolve_left (fun h ↦ ha2_odd h.1) |>.2
      have h2D : 2 * (D' * (A₁ ^ 2 + a * A₃ ^ 2)) = 16 * k64 - a₀ ^ 2 - a * a₂ ^ 2 := by linarith
      rcases ha8 with ha8 | ha8 <;>
        (have hma2 : (a * a₂ ^ 2) % 8 = a % 8 := by rw [Int.mul_emod, ha8, hs2]; omega
         have hD_val : (D' * (A₁ ^ 2 + a * A₃ ^ 2)) % 4 = (if a % 8 = 1 then 3 else 2) := by omega
         have ha4 : a % 4 = (a % 8) % 4 := by omega
         rcases hsq4 A₁ with ⟨_, hs1⟩ | ⟨_, hs1⟩ <;> rcases hsq4 A₃ with ⟨_, hs3⟩ | ⟨_, hs3⟩ <;>
          (have hm3 : (a * A₃ ^ 2) % 4 = (a % 4 * (A₃ ^ 2 % 4)) % 4 := Int.mul_emod _ _ _
           rw [ha4, ha8, hs3] at hm3
           have hmD : (D' * (A₁ ^ 2 + a * A₃ ^ 2)) % 4 = (A₁ ^ 2 + a * A₃ ^ 2) % 4 := by
             rw [Int.mul_emod, hD']; omega
           omega))

set_option maxHeartbeats 1000000 in
private lemma genusChar_CW11_eq_chiD_neg11 {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund) :
    let hP_fund := (GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP).isFundamentalDiscr
    letI : NeZero P.natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr hP_fund
    (GrossGenus.genusCharClassGroup hD_neg hD_fund
      (Finset.singleton_subset_iff.mpr hP) (CW11 hD_neg hD_fund hχ11) : ℂ) =
      TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ) := by
  intro hP_fund
  classical
  let : NeZero P.natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr hP_fund
  have hP_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  obtain ⟨hp_prime, ⟨kP, hkP1, hkP_eq⟩, hP_dvd_D, hp_dvd_D, hcop_P_iff, hp_ne11⟩ :=
    primeDiscrsOf_props11 hD_neg hD_fund hχ11 hP
  set p := GrossTraceLocal.primeOfPrimeDiscr P
  set C_W := CW11 hD_neg hD_fund hχ11
  obtain ⟨I_W, hIW_cls, hIW_cop⟩ := coprime_rep_of_classGroup11 hD_neg hD_fund hP C_W
  -- Get an intertwiner `c ∈ O11 i₀` of norm `Ideal.absNorm I_W.1` between `baseX11` and `tau11 (conjX11 baseX11)`!
  set x₀ := baseX11 hD_neg hD_fund hχ11
  set i₀ := x₀.out.1
  set φ₀ := x₀.out.2
  have hx₀_out : (⟦⟨i₀, φ₀⟩⟧ : X11 D) = x₀ := Quotient.out_eq x₀
  have htau_eq : tau11 D (conjX11 D x₀) = clKAct11 hD_neg hD_fund C_W x₀ := by
    have h1 := ((clK_equiv_X11Pos hD_neg hD_fund hχ11).apply_symm_apply
      ⟨tau11 D (conjX11 D x₀), tau11_conjX11_mem_X11Pos hD_neg hD_fund hχ11⟩).symm
    exact congrArg Subtype.val h1
  have hI_pos : 0 < Ideal.absNorm I_W.1 :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (nonZeroDivisors.ne_zero I_W.2))
  have hcnt_pos : 0 < GrossGenus.idealClassCount (D := D) C_W⁻¹ (Ideal.absNorm I_W.1) := by
    have hconj_mem : ⟨conjIdeal I_W.1, mem_nonZeroDivisors_of_ne_zero (by
        intro hb
        have h1 : I_W.1 = conjIdeal (conjIdeal I_W.1) := by
          ext x
          have hmem : x ∈ conjIdeal (conjIdeal I_W.1) ↔ x ∈ I_W.1 := by
            rw [mem_conjIdeal_iff, mem_conjIdeal_iff, conjOK_invol]
          exact hmem.symm
        rw [hb] at h1
        have h2 : I_W.1 = ⊥ := by
          rw [eq_bot_iff]; intro x hx; rw [h1, mem_conjIdeal_iff] at hx
          have : conjOK x = 0 := Ideal.mem_bot.mp hx
          have : x = 0 := by rw [← conjOK_invol x, this, map_zero]
          exact Ideal.mem_bot.mpr this
        exact nonZeroDivisors.ne_zero I_W.2 h2)⟩ ∈
        (Ideal.absNormFiber (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) (Ideal.absNorm I_W.1)).filter
          (fun L ↦ ClassGroup.mk0 L = C_W⁻¹) := by
      rw [Finset.mem_filter, Ideal.mem_absNormFiber]
      refine ⟨?_, ?_⟩
      · have heq : (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) ⧸ conjIdeal I_W.1) ≃+*
            (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) ⧸ I_W.1) :=
          Ideal.quotientEquiv (conjIdeal I_W.1) I_W.1 conjOK (by
            symm
            refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun y hy ↦ (mem_conjIdeal_iff _ _).mp hy)
              (fun x hx ↦ ?_)
            rw [← conjOK_invol x]
            exact Ideal.mem_map_of_mem _ ((mem_conjIdeal_iff _ _).mpr (by rwa [conjOK_invol])))
        rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
        exact Nat.card_congr heq.toEquiv
      · rw [classGroup_mk0_conjIdeal hD_neg, hIW_cls]
    exact Finset.card_pos.mpr ⟨_, hconj_mem⟩
  let conjAlg : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] QuadraticAlgebra ℚ (D : ℚ) 0 :=
    { toFun := fun z ↦ ⟨z.re, -z.im⟩
      map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      map_mul' := fun x y ↦ by ext <;> simp; ring
      map_zero' := by ext <;> simp
      map_add' := fun x y ↦ by ext <;> simp; ring
      commutes' := fun r ↦ by ext <;> simp }
  let φW : Emb11 D i₀ :=
    ⟨j11Conj.toAlgHom.comp (φ₀.1.comp conjAlg), by
      have hconj_ω : conjAlg (omegaD D) = ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) - omegaD D := by
        ext <;> simp [conjAlg, omegaD]; ring
      change j11Conj (φ₀.1 (conjAlg (omegaD D))) ∈ O11 i₀
      rw [hconj_ω, map_sub]
      have hD_map : φ₀.1 ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) = (D : B11) := by
        change φ₀.1 (algebraMap ℚ _ (D : ℚ)) = (D : B11)
        rw [AlgHom.commutes]; ext <;> simp
      rw [hD_map]
      have hsub : (D : B11) - φ₀.1 (omegaD D) ∈ O11 i₀ := (O11 i₀).sub_mem (intCast_mem (O11 i₀) D) φ₀.2
      cases hi₀ : i₀
      · rw [hi₀] at hsub; exact j11Conj_O1 hsub
      · rw [hi₀] at hsub; exact j11Conj_O2 hsub⟩
  have hcard_int := card_intertwining_11_eq hD_neg hD_fund (φ₁ := φ₀) (φ₂ := φW) C_W (by
      rw [hx₀_out]
      have htau_mk : (⟦⟨i₀, φW⟩⟧ : X11 D) = tau11 D (conjX11 D x₀) := by
        conv_rhs => rw [← hx₀_out]
        apply Quotient.sound
        refine ⟨rfl, 1, fun z ↦ ?_⟩
        show j11Conj (φ₀.1 (conjK D z)) = (1 : B11) * φW.1 z * invB11 (1 : B11)
        have hinv1 : invB11 (1 : B11) = 1 := by simp [invB11, nrd]
        rw [hinv1, one_mul, mul_one]
        show j11Conj (φ₀.1 (conjK D z)) = j11Conj (φ₀.1 (conjAlg z))
        rfl
      rw [htau_mk, htau_eq]) hI_pos
  have hw_pos : 0 < Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ := by
    have := GrossGenus.card_units_O_D hD_neg hD_fund; split_ifs at this <;> omega
  have hset_ne : {b ∈ (bimod11 i₀ i₀ : Set B11) |
      φ₀.1 ⟨0, 1⟩ * b = b * φW.1 ⟨0, 1⟩ ∧
      nrd b = nrdScale11 i₀ i₀ * (Ideal.absNorm I_W.1 : ℚ)}.Nonempty := by
    have hpos : 0 < {b ∈ (bimod11 i₀ i₀ : Set B11) |
        φ₀.1 ⟨0, 1⟩ * b = b * φW.1 ⟨0, 1⟩ ∧
        nrd b = nrdScale11 i₀ i₀ * (Ideal.absNorm I_W.1 : ℚ)}.ncard := by
      rw [hcard_int]; exact Nat.mul_pos hw_pos hcnt_pos
    exact Set.nonempty_of_ncard_ne_zero hpos.ne'
  obtain ⟨c, hc_mem, hc_comm, hc_nrd⟩ := hset_ne
  have hsc1 : nrdScale11 i₀ i₀ = 1 := by simp [nrdScale11]
  rw [hsc1, one_mul] at hc_nrd
  have hc_O11 : c ∈ O11 i₀ := by
    cases hi₀ : i₀ <;> (rw [hi₀] at hc_mem; simpa [bimod11, O11] using hc_mem)
  set δ₀ := φ₀.1 ⟨0, 1⟩
  set z := c * j11
  have hz_O11 : z ∈ O11 i₀ := (O11 i₀).mul_mem hc_O11 (j11_mem_O11 i₀)
  have hδ₀_O11 : δ₀ ∈ O11 i₀ := by
    have h2ω : (2 : ℚ) • φ₀.1 (omegaD D) - ((D : ℚ) : B11) = δ₀ := by
      have := congrArg φ₀.1 (two_smul_omegaD_sub_D (D := D))
      rw [map_sub, map_smul] at this
      have hD_map : φ₀.1 ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) = ((D : ℚ) : B11) := by
        change φ₀.1 (algebraMap ℚ _ (D : ℚ)) = ((D : ℚ) : B11)
        rw [AlgHom.commutes]; ext <;> simp
      rwa [hD_map] at this
    rw [← h2ω]
    have h2 : (2 : ℚ) • φ₀.1 (omegaD D) = (2 : ℤ) • φ₀.1 (omegaD D) := by norm_cast
    have hD_mem : ((D : ℚ) : B11) ∈ O11 i₀ := by
      have : ((D : ℚ) : B11) = (D : B11) := by norm_cast
      rw [this]; exact intCast_mem (O11 i₀) D
    rw [h2]; exact (O11 i₀).sub_mem ((O11 i₀).zsmul_mem φ₀.2 2) hD_mem
  have hδ₀_re : δ₀.re = 0 := by
    have hsq := phi_delta_sq φ₀.1
    have hre := congrArg QuaternionAlgebra.re hsq
    have hi := congrArg QuaternionAlgebra.imI hsq
    have hj := congrArg QuaternionAlgebra.imJ hsq
    have hk := congrArg QuaternionAlgebra.imK hsq
    simp at hre hi hj hk
    by_contra hne
    have h1 : δ₀.imI = 0 := (mul_eq_zero.mp (by linarith : δ₀.re * δ₀.imI = 0)).resolve_left hne
    have h2 : δ₀.imJ = 0 := (mul_eq_zero.mp (by linarith : δ₀.re * δ₀.imJ = 0)).resolve_left hne
    have h3 : δ₀.imK = 0 := (mul_eq_zero.mp (by linarith : δ₀.re * δ₀.imK = 0)).resolve_left hne
    rw [h1, h2, h3] at hre
    have hD_lt : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
    nlinarith [sq_nonneg δ₀.re]
  have hD_abs_q : (D.natAbs : ℚ) = -(D : ℚ) := by
    have h1 : (D.natAbs : ℤ) = -D := Int.ofNat_natAbs_of_nonpos hD_neg.le
    have h2 : ((D.natAbs : ℤ) : ℚ) = ((-D : ℤ) : ℚ) := by rw [h1]
    rw [Int.cast_natCast, Int.cast_neg] at h2; exact h2
  have hδ₀_nrd : nrd δ₀ = (D.natAbs : ℚ) := by
    rw [nrd_algHom_B11 hD_neg φ₀.1 ⟨0, 1⟩]; simp [hD_abs_q]
  have hz_nrd : nrd z = 11 * (Ideal.absNorm I_W.1 : ℚ) := by
    rw [nrd_mul_B11, hc_nrd, nrd_j11]; ring
  have hδ₀_z_anti : δ₀ * z = -(z * δ₀) := by
    have htau_δ : φW.1 ⟨0, 1⟩ = j11Conj (-δ₀) := by
      show j11Conj (φ₀.1 ⟨0, -1⟩) = j11Conj (-δ₀)
      have hneg : (⟨0, -1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = -⟨0, 1⟩ := by ext <;> simp
      rw [hneg, map_neg]
    rw [htau_δ] at hc_comm
    have hj_conj : ∀ x : B11, j11Conj x * j11 = j11 * x := fun x ↦ by
      change ((-1 / 11 : ℚ) • (j11 * x * j11)) * j11 = j11 * x
      rw [Algebra.smul_mul_assoc, mul_assoc (j11 * x), j11_sq]
      have h1 : (j11 * x) * (⟨-11, 0, 0, 0⟩ : B11) = (-11 : ℚ) • (j11 * x) := by ext <;> simp <;> ring
      rw [h1, smul_smul]; norm_num
    calc δ₀ * z = (δ₀ * c) * j11 := (mul_assoc _ _ _).symm
      _ = c * (j11Conj (-δ₀) * j11) := by rw [hc_comm, mul_assoc]
      _ = c * (j11 * (-δ₀)) := by rw [hj_conj]
      _ = -(z * δ₀) := by simp only [z, mul_neg, mul_assoc]
  have hz_re : z.re = 0 := by
    have hsum0 : δ₀ * z + z * δ₀ = 0 := by rw [hδ₀_z_anti, neg_add_cancel]
    have hi := congrArg QuaternionAlgebra.imI hsum0
    have hj := congrArg QuaternionAlgebra.imJ hsum0
    have hk := congrArg QuaternionAlgebra.imK hsum0
    simp [hδ₀_re] at hi hj hk
    have h1 : z.re * δ₀.imI = 0 := by linarith
    have h2 : z.re * δ₀.imJ = 0 := by linarith
    have h3 : z.re * δ₀.imK = 0 := by linarith
    have hsq : z.re ^ 2 * (δ₀.imI ^ 2 + 11 * δ₀.imJ ^ 2 + 11 * δ₀.imK ^ 2) = 0 := by
      linear_combination (z.re * δ₀.imI) * h1 + (11 * z.re * δ₀.imJ) * h2 + (11 * z.re * δ₀.imK) * h3
    have hdn : δ₀.imI ^ 2 + 11 * δ₀.imJ ^ 2 + 11 * δ₀.imK ^ 2 = (D.natAbs : ℚ) := by
      have := hδ₀_nrd; rw [nrd, hδ₀_re] at this; linarith
    rw [hdn] at hsq
    have hDne : (D.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hD_neg.ne)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_right hDne)
  -- Helper: every `x ∈ O11 i₀` with `x.re = 0` has `4 • x = ⟨0, a, b, c⟩` for integers `a, b, c`!
  have h4_int : ∀ x ∈ O11 i₀, x.re = 0 → ∃ a b c : ℤ, (4 : ℚ) • x = ⟨0, (a : ℚ), (b : ℚ), (c : ℚ)⟩ := by
    intro x hx hre
    cases hi₀ : i₀
    · rw [hi₀] at hx; obtain ⟨w, rfl⟩ := hx
      rw [TauTrack.GrossZagier.ofCoord_O1] at hre
      refine ⟨4 * w 1 + 2 * w 3, 2 * w 2, 2 * w 3, ?_⟩
      ext
      · simp [TauTrack.GrossZagier.ofCoord_O1]; linarith
      · simp [TauTrack.GrossZagier.ofCoord_O1]; ring
      · simp [TauTrack.GrossZagier.ofCoord_O1]; ring
      · simp [TauTrack.GrossZagier.ofCoord_O1]; ring
    · rw [hi₀] at hx; obtain ⟨w, rfl⟩ := hx
      rw [TauTrack.GrossZagier.ofCoord_O2] at hre
      refine ⟨-w 1 - 4 * w 2 + 3 * w 3, 2 * w 2 + 2 * w 3, w 1 + w 3, ?_⟩
      ext
      · simp [TauTrack.GrossZagier.ofCoord_O2]; linarith
      · simp [TauTrack.GrossZagier.ofCoord_O2]; ring
      · simp [TauTrack.GrossZagier.ofCoord_O2]; ring
      · simp [TauTrack.GrossZagier.ofCoord_O2]; ring
  have mul_star_eq_nrd_B11 : ∀ x : B11, x * star x = ⟨nrd x, 0, 0, 0⟩ := fun x ↦ by
    ext <;> simp [nrd] <;> ring
  -- Now split into `p ≠ 2` (odd prime discriminant) vs `p = 2` (`P ∈ {-4, 8, -8}`)!
  have hchi_IW_eq : TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1) =
      TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ) := by
    by_cases hp2 : p = 2
    · -- Even `P ∈ {-4, 8, -8}`: use Hensel lifting + mod-64 contradiction!
      set a : ℤ := 11 * (Ideal.absNorm I_W.1 : ℤ)
      have ha_odd : Odd a := by
        have hI_odd : Odd (Ideal.absNorm I_W.1) := by
          have h2 : ¬ 2 ∣ Ideal.absNorm I_W.1 := by
            intro h
            have hcop2 : Nat.Coprime (Ideal.absNorm I_W.1) 2 := by
              change Nat.Coprime (Ideal.absNorm I_W.1) p at hIW_cop
              rwa [hp2] at hIW_cop
            have : 2 ∣ 1 := hcop2.symm ▸ Nat.dvd_gcd dvd_rfl h; omega
          exact Nat.odd_iff.mpr (by omega)
        obtain ⟨r, hr⟩ := hI_odd
        exact ⟨11 * r + 5, by omega⟩
      have ha_pos : 0 < a := by positivity
      -- Obtain `D' = ∏ Q ∈ primeDiscrsOf \ {P}, Q`, with `D = P * D'` and `D' ≡ 1 mod 4`!
      set D' := ∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund \ {P}, Q
      have hPD' : P * D' = D := by
        have h1 : (∏ Q ∈ ({P} : Finset ℤ), Q) * D' = ∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund, Q := by
          rw [← Finset.prod_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr hP)]
        rwa [Finset.prod_singleton, GrossGenus.primeDiscrsOf_prod hD_fund] at h1
      have hD'_mod4 : D' % 4 = 1 := by
        have hprod_mod4 : ∀ s : Finset ℤ, s ⊆ GrossGenus.primeDiscrsOf hD_fund \ {P} →
            (∏ Q ∈ s, Q) % 4 = 1 := by
          intro s
          induction s using Finset.induction with
          | empty => intro _; simp
          | @insert Q s hQ ih =>
            intro hs
            rw [Finset.prod_insert hQ]
            have hQ_mem : Q ∈ GrossGenus.primeDiscrsOf hD_fund :=
              (Finset.mem_sdiff.mp (hs (Finset.mem_insert_self Q s))).1
            have hQ_neP : Q ≠ P := by
              intro h; exact (Finset.mem_sdiff.mp (hs (Finset.mem_insert_self Q s))).2 (Finset.mem_singleton.mpr h)
            have hQ_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hQ_mem
            have hQ_odd : Q % 4 = 1 := by
              rcases TauCeti.Multiquadratic.isPrimeDiscriminant_iff.mp hQ_pd with hev | ⟨q, hq, hqodd, rfl⟩
              · exfalso
                have hcop := GrossGenus.isCoprime_of_mem_primeDiscrsOf hD_fund hP hQ_mem hQ_neP.symm
                have h2P : (2 : ℤ) ∣ P := by
                  have h2nat : 2 ∣ P.natAbs := by
                    rw [hkP_eq]; rw [hp2]; exact dvd_pow_self 2 (by omega)
                  exact Int.natCast_dvd.mpr h2nat
                have h2Q : (2 : ℤ) ∣ Q := by
                  rcases TauCeti.Multiquadratic.isEvenPrimeDiscriminant_iff.mp hev with rfl | rfl | rfl <;> decide
                have h21 : (2 : ℤ) ∣ 1 := hcop.isUnit_of_dvd' h2P h2Q |> IsUnit.dvd
                omega
              · have hQ_fund := hQ_pd.isFundamentalDiscr
                rcases Int.isFundamentalDiscr_iff_squarefree.mp hQ_fund with ⟨h1, _⟩ | ⟨h4, _, _⟩
                · exact h1
                · exfalso
                  have h2Q : 2 ∣ (TauCeti.Multiquadratic.oddPrimeDiscriminant q).natAbs :=
                    dvd_trans (by decide : 2 ∣ 4) (Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero h4))
                  rw [TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs] at h2Q
                  obtain ⟨r, hr⟩ := hqodd; obtain ⟨s, hs⟩ := h2Q; omega
            have hs_mod4 := ih ((Finset.subset_insert Q s).trans hs)
            rw [Int.mul_emod, hQ_odd, hs_mod4]; norm_num
        exact hprod_mod4 _ (Finset.Subset.refl _)
      -- Compute coordinates of `q₀ = ⟨t, 2, 1, 0⟩` in the orthogonal basis `(1, δ₀, z, δ₀ * z)`!
      obtain ⟨u₁, u₂, u₃, h4δ⟩ := h4_int δ₀ hδ₀_O11 hδ₀_re
      obtain ⟨v₁, v₂, v₃, h4z⟩ := h4_int z hz_O11 hz_re
      set M : ℕ := 16 * D.natAbs * a.natAbs
      have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hD_neg.ne)) (Int.natAbs_pos.mpr ha_pos.ne')
      let v2M : ℕ := M.factorization 2
      obtain ⟨t, ht_odd, ht_dvd⟩ := hensel_sq_add_fifteen (2 * v2M + 10)
      let q₀ : B11 := ⟨(t : ℚ), 2, 1, 0⟩
      -- Explicit projections in `(1, δ₀, z, δ₀ * z)`:
      have hδz_re_zero : (δ₀ * z).re = 0 := by
        have h1 := congrArg QuaternionAlgebra.re hδ₀_z_anti
        have hcomm : (z * δ₀).re = (δ₀ * z).re := by simp; ring
        rw [QuaternionAlgebra.re_neg, hcomm] at h1; linarith
      have horth_re : ∀ (r₀ r₁ r₂ r₃ : ℚ),
          nrd ((⟨r₀, 0, 0, 0⟩ : B11) + r₁ • δ₀ + r₂ • z + r₃ • (δ₀ * z)) =
            r₀ ^ 2 + (D.natAbs : ℚ) * r₁ ^ 2 + (a : ℚ) * r₂ ^ 2 + (D.natAbs : ℚ) * (a : ℚ) * r₃ ^ 2 := by
        intro r₀ r₁ r₂ r₃
        have h1 : star ((⟨r₀, 0, 0, 0⟩ : B11) + r₁ • δ₀ + r₂ • z + r₃ • (δ₀ * z)) =
            (⟨r₀, 0, 0, 0⟩ : B11) - r₁ • δ₀ - r₂ • z - r₃ • (δ₀ * z) := by
          have hre_dz : (δ₀ * z).re = 0 := hδz_re_zero
          ext
          · simp only [QuaternionAlgebra.re_star, QuaternionAlgebra.re_add, QuaternionAlgebra.re_sub,
              QuaternionAlgebra.re_smul, smul_eq_mul, hδ₀_re, hz_re, hre_dz]; ring
          · simp; ring
          · simp; ring
          · simp; ring
        have hprod : ((⟨r₀, 0, 0, 0⟩ : B11) + r₁ • δ₀ + r₂ • z + r₃ • (δ₀ * z)) *
            star ((⟨r₀, 0, 0, 0⟩ : B11) + r₁ • δ₀ + r₂ • z + r₃ • (δ₀ * z)) =
            ⟨r₀ ^ 2 + (D.natAbs : ℚ) * r₁ ^ 2 + (a : ℚ) * r₂ ^ 2 + (D.natAbs : ℚ) * (a : ℚ) * r₃ ^ 2, 0, 0, 0⟩ := by
          rw [h1]
          have hδ2 : δ₀ * δ₀ = ⟨-(D.natAbs : ℚ), 0, 0, 0⟩ := by
            rw [phi_delta_sq φ₀.1, show (D : ℚ) = -(D.natAbs : ℚ) by linarith [hD_abs_q]]
            ext <;> simp
          have hz2 : z * z = ⟨-(a : ℚ), 0, 0, 0⟩ := by
            have hmul := mul_star_eq_nrd_B11 z
            have hsz : star z = -z := by ext <;> simp [hz_re]
            rw [hsz, mul_neg, hz_nrd] at hmul
            have : z * z = -⟨11 * (Ideal.absNorm I_W.1 : ℚ), 0, 0, 0⟩ := neg_inj.mp (by simpa using hmul)
            rw [this]; dsimp only [a]; push_cast; ext <;> simp
          have hδz2 : (δ₀ * z) * (δ₀ * z) = ⟨-((D.natAbs : ℚ) * (a : ℚ)), 0, 0, 0⟩ := by
            calc (δ₀ * z) * (δ₀ * z) = δ₀ * (z * δ₀) * z := by simp only [mul_assoc]
              _ = δ₀ * (-(δ₀ * z)) * z := by rw [← neg_eq_iff_eq_neg.mpr hδ₀_z_anti]
              _ = -((δ₀ * δ₀) * (z * z)) := by simp only [mul_neg, neg_mul, mul_assoc]
              _ = -(⟨-(D.natAbs : ℚ), 0, 0, 0⟩ * ⟨-(a : ℚ), 0, 0, 0⟩) := by rw [hδ2, hz2]
              _ = ⟨-((D.natAbs : ℚ) * (a : ℚ)), 0, 0, 0⟩ := by ext <;> simp
          have hcomm_r : ∀ (c : ℚ) (x : B11), (⟨c, 0, 0, 0⟩ : B11) * x = c • x := fun c x ↦ by ext <;> simp
          have hcomm_r' : ∀ (c : ℚ) (x : B11), x * (⟨c, 0, 0, 0⟩ : B11) = c • x := fun c x ↦ by ext <;> simp <;> ring
          have hδ_δz : δ₀ * (δ₀ * z) = -(D.natAbs : ℚ) • z := by
            rw [← mul_assoc, hδ2, hcomm_r]
          have hδz_δ : (δ₀ * z) * δ₀ = (D.natAbs : ℚ) • z := by
            rw [mul_assoc, ← neg_eq_iff_eq_neg.mpr hδ₀_z_anti, mul_neg, ← mul_assoc, hδ2, hcomm_r,
              _root_.neg_smul, neg_neg]
          have hz_δz : z * (δ₀ * z) = (a : ℚ) • δ₀ := by
            rw [← mul_assoc, ← neg_eq_iff_eq_neg.mpr hδ₀_z_anti, neg_mul, mul_assoc, hz2, hcomm_r',
              _root_.neg_smul, neg_neg]
          have hδz_z : (δ₀ * z) * z = -(a : ℚ) • δ₀ := by
            rw [mul_assoc, hz2, hcomm_r']
          have hzd : z * δ₀ = -(δ₀ * z) := (neg_eq_iff_eq_neg.mpr hδ₀_z_anti).symm
          simp only [add_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
            hcomm_r, hcomm_r', hδ2, hz2, hδz2, hδ_δz, hδz_δ, hz_δz, hδz_z, hzd]
          ext <;> simp <;> ring
        have hre := congrArg QuaternionAlgebra.re hprod
        rw [mul_star_eq_nrd_B11] at hre
        simpa using hre
      -- Express `q₀` as `r₀ + r₁ • δ₀ + r₂ • z + r₃ • (δ₀ * z)`!
      let r₀ : ℚ := q₀.re
      let r₁ : ℚ := -(q₀ * δ₀).re / (D.natAbs : ℚ)
      let r₂ : ℚ := -(q₀ * z).re / (a : ℚ)
      let r₃ : ℚ := -(q₀ * (δ₀ * z)).re / ((D.natAbs : ℚ) * (a : ℚ))
      have hq₀_exp : q₀ = (⟨r₀, 0, 0, 0⟩ : B11) + r₁ • δ₀ + r₂ • z + r₃ • (δ₀ * z) := by
        set e : B11 := q₀ - ((⟨r₀, 0, 0, 0⟩ : B11) + r₁ • δ₀ + r₂ • z + r₃ • (δ₀ * z))
        have hδz_re : (δ₀ * z).re = 0 := hδz_re_zero
        have hD_ne : (D.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hD_neg.ne)
        have ha_ne : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha_pos.ne'
        have hδ2_re : (δ₀ * δ₀).re = -(D.natAbs : ℚ) := by
          rw [phi_delta_sq φ₀.1]; simp [hD_abs_q]
        have hz2_re : (z * z).re = -(a : ℚ) := by
          have hmul := mul_star_eq_nrd_B11 z
          have hsz : star z = -z := by ext <;> simp [hz_re]
          rw [hsz, mul_neg, hz_nrd] at hmul
          have h1 := congrArg QuaternionAlgebra.re hmul
          simp only [QuaternionAlgebra.re_neg] at h1
          dsimp only [a]; push_cast; linarith
        have hδz2_re : ((δ₀ * z) * (δ₀ * z)).re = -((D.natAbs : ℚ) * (a : ℚ)) := by
          have h1 : (δ₀ * z) * (δ₀ * z) = -((δ₀ * δ₀) * (z * z)) := by
            calc (δ₀ * z) * (δ₀ * z) = δ₀ * (z * δ₀) * z := by simp only [mul_assoc]
              _ = δ₀ * (-(δ₀ * z)) * z := by rw [← neg_eq_iff_eq_neg.mpr hδ₀_z_anti]
              _ = -((δ₀ * δ₀) * (z * z)) := by simp only [mul_neg, neg_mul, mul_assoc]
          rw [h1]
          have hδ2 : δ₀ * δ₀ = ⟨-(D.natAbs : ℚ), 0, 0, 0⟩ := by
            rw [phi_delta_sq φ₀.1, show (D : ℚ) = -(D.natAbs : ℚ) by linarith [hD_abs_q]]
            ext <;> simp
          have hz2 : z * z = ⟨-(a : ℚ), 0, 0, 0⟩ := by
            have hmul := mul_star_eq_nrd_B11 z
            have hsz : star z = -z := by ext <;> simp [hz_re]
            rw [hsz, mul_neg, hz_nrd] at hmul
            have : z * z = -⟨11 * (Ideal.absNorm I_W.1 : ℚ), 0, 0, 0⟩ := neg_inj.mp (by simpa using hmul)
            rw [this]; dsimp only [a]; push_cast; ext <;> simp
          rw [hδ2, hz2]; simp
        have he0 : e.re = 0 := by simp [e, r₀, hδ₀_re, hz_re, hδz_re]
        have he1 : (e * δ₀).re = 0 := by
          have h1 : (z * δ₀).re = 0 := by rw [← neg_eq_iff_eq_neg.mpr hδ₀_z_anti]; simp [hδz_re]
          have h2 : ((δ₀ * z) * δ₀).re = 0 := by
            rw [mul_assoc, ← neg_eq_iff_eq_neg.mpr hδ₀_z_anti, mul_neg, ← mul_assoc, phi_delta_sq φ₀.1]
            simp [hz_re]
          simp only [e, sub_mul, add_mul, Algebra.smul_mul_assoc, QuaternionAlgebra.re_sub,
            QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul, smul_eq_mul, hδ2_re, h1, h2]
          have h3 : ((⟨r₀, 0, 0, 0⟩ : B11) * δ₀).re = 0 := by simp [hδ₀_re]
          rw [h3]; dsimp only [r₁]; field_simp [hD_ne]; ring
        have he2 : (e * z).re = 0 := by
          have h1 : ((δ₀ * z) * z).re = 0 := by
            have hz2 : z * z = ⟨-(a : ℚ), 0, 0, 0⟩ := by
              have hmul := mul_star_eq_nrd_B11 z
              have hsz : star z = -z := by ext <;> simp [hz_re]
              rw [hsz, mul_neg, hz_nrd] at hmul
              have : z * z = -⟨11 * (Ideal.absNorm I_W.1 : ℚ), 0, 0, 0⟩ := neg_inj.mp (by simpa using hmul)
              rw [this]; dsimp only [a]; push_cast; ext <;> simp
            rw [mul_assoc, hz2]; simp [hδ₀_re]
          simp only [e, sub_mul, add_mul, Algebra.smul_mul_assoc, QuaternionAlgebra.re_sub,
            QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul, smul_eq_mul, hz2_re, hδz_re, h1]
          have h3 : ((⟨r₀, 0, 0, 0⟩ : B11) * z).re = 0 := by simp [hz_re]
          rw [h3]; dsimp only [r₂]; field_simp [ha_ne]; ring
        have he3 : (e * (δ₀ * z)).re = 0 := by
          have h1 : (δ₀ * (δ₀ * z)).re = 0 := by
            rw [← mul_assoc, phi_delta_sq φ₀.1]; simp [hz_re]
          have h2 : (z * (δ₀ * z)).re = 0 := by
            have hz2 : z * z = ⟨-(a : ℚ), 0, 0, 0⟩ := by
              have hmul := mul_star_eq_nrd_B11 z
              have hsz : star z = -z := by ext <;> simp [hz_re]
              rw [hsz, mul_neg, hz_nrd] at hmul
              have : z * z = -⟨11 * (Ideal.absNorm I_W.1 : ℚ), 0, 0, 0⟩ := neg_inj.mp (by simpa using hmul)
              rw [this]; dsimp only [a]; push_cast; ext <;> simp
            rw [← mul_assoc, ← neg_eq_iff_eq_neg.mpr hδ₀_z_anti, neg_mul, mul_assoc, hz2]; simp [hδ₀_re]
          simp only [e, sub_mul, add_mul, Algebra.smul_mul_assoc, QuaternionAlgebra.re_sub,
            QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul, smul_eq_mul, hδz2_re, h1, h2]
          have h3 : ((⟨r₀, 0, 0, 0⟩ : B11) * (δ₀ * z)).re = 0 := by simp [hδz_re]
          rw [h3]; dsimp only [r₃]; field_simp [hD_ne, ha_ne]; ring
        -- Now `e.re = 0`, and `e` is orthogonal to the 3 orthogonal pure-imaginary vectors `δ₀, z, δ₀ * z`!
        -- Hence `nrd e = 0`, so `e = 0`!
        have he_zero : e = 0 := by
          by_contra hne
          -- The 4 vectors `e, δ₀, z, δ₀ * z` have `re = 0`, so their `(imI, imJ, imK)` are 4 nonzero
          -- pairwise orthogonal vectors in `ℚ³` under `x₁ y₁ + 11 x₂ y₂ + 11 x₃ y₃` — impossible!
          have hdot : ∀ x y : B11, x.re = 0 → y.re = 0 → (x * y).re = 0 →
              x.imI * y.imI + 11 * x.imJ * y.imJ + 11 * x.imK * y.imK = 0 := by
            intro x y hx hy hxy; simp [hx, hy] at hxy; linarith
          have hd1 := hdot e δ₀ he0 hδ₀_re he1
          have hd2 := hdot e z he0 hz_re he2
          have hd3 := hdot e (δ₀ * z) he0 hδz_re he3
          have h12 := hdot δ₀ z hδ₀_re hz_re hδz_re
          -- Notice `(δ₀ * z)` has `(imI, imJ, imK) = (11*(δ₀.imJ*z.imK - δ₀.imK*z.imJ), δ₀.imK*z.imI - δ₀.imI*z.imK, δ₀.imI*z.imJ - δ₀.imJ*z.imI)`!
          -- By Lagrange's identity in `(1, 11, 11)` metric:
          -- `nrd e * (nrd δ₀ * nrd z) = nrd δ₀ * (e·z)² + nrd z * (e·δ₀)² + (e·(δ₀*z))² = 0`!
          have hlag : (e.imI ^ 2 + 11 * e.imJ ^ 2 + 11 * e.imK ^ 2) *
              ((δ₀.imI ^ 2 + 11 * δ₀.imJ ^ 2 + 11 * δ₀.imK ^ 2) * (z.imI ^ 2 + 11 * z.imJ ^ 2 + 11 * z.imK ^ 2) -
                (δ₀.imI * z.imI + 11 * δ₀.imJ * z.imJ + 11 * δ₀.imK * z.imK) ^ 2) =
              (e.imI * (δ₀ * z).imI + 11 * e.imJ * (δ₀ * z).imJ + 11 * e.imK * (δ₀ * z).imK) ^ 2 +
              (δ₀.imI ^ 2 + 11 * δ₀.imJ ^ 2 + 11 * δ₀.imK ^ 2) *
                (e.imI * z.imI + 11 * e.imJ * z.imJ + 11 * e.imK * z.imK) ^ 2 +
              (z.imI ^ 2 + 11 * z.imJ ^ 2 + 11 * z.imK ^ 2) *
                (e.imI * δ₀.imI + 11 * e.imJ * δ₀.imJ + 11 * e.imK * δ₀.imK) ^ 2 -
              2 * (δ₀.imI * z.imI + 11 * δ₀.imJ * z.imJ + 11 * δ₀.imK * z.imK) *
                (e.imI * δ₀.imI + 11 * e.imJ * δ₀.imJ + 11 * e.imK * δ₀.imK) *
                (e.imI * z.imI + 11 * e.imJ * z.imJ + 11 * e.imK * z.imK) := by
            simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
              hδ₀_re, hz_re]
            ring
          rw [h12, hd1, hd2, hd3] at hlag
          have hne_e : 0 < e.imI ^ 2 + 11 * e.imJ ^ 2 + 11 * e.imK ^ 2 := by
            have := nrd_pos_B11 hne; rw [nrd, he0] at this; linarith
          have hne_d : 0 < δ₀.imI ^ 2 + 11 * δ₀.imJ ^ 2 + 11 * δ₀.imK ^ 2 := by
            have := hδ₀_nrd; rw [nrd, hδ₀_re] at this
            have : (0 : ℚ) < (D.natAbs : ℚ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hD_neg.ne)
            linarith
          have hne_z : 0 < z.imI ^ 2 + 11 * z.imJ ^ 2 + 11 * z.imK ^ 2 := by
            have := hz_nrd; rw [nrd, hz_re] at this
            have : (0 : ℚ) < 11 * (Ideal.absNorm I_W.1 : ℚ) := by positivity
            linarith
          nlinarith [mul_pos hne_e (mul_pos hne_d hne_z)]
        exact (sub_eq_zero.mp he_zero)
      -- Clear denominators by multiplying `(r₀, r₁, r₂, r₃)` by `M = 16 * D.natAbs * a.natAbs`!
      have hMr : ∃ B₀ B₁ B₂ B₃ : ℤ,
          (M : ℚ) * r₀ = B₀ ∧ (M : ℚ) * r₁ = B₁ ∧ (M : ℚ) * r₂ = B₂ ∧ (M : ℚ) * r₃ = B₃ ∧
          B₀ = (M : ℤ) * t := by
        have hδ_eq : δ₀ = ⟨0, (u₁ : ℚ) / 4, (u₂ : ℚ) / 4, (u₃ : ℚ) / 4⟩ := by
          have h1 := congrArg ((1 / 4 : ℚ) • ·) h4δ
          rw [smul_smul, show (1 / 4 : ℚ) * 4 = 1 by norm_num, one_smul] at h1
          rw [h1]; ext <;> simp <;> ring
        have hz_eq : z = ⟨0, (v₁ : ℚ) / 4, (v₂ : ℚ) / 4, (v₃ : ℚ) / 4⟩ := by
          have h1 := congrArg ((1 / 4 : ℚ) • ·) h4z
          rw [smul_smul, show (1 / 4 : ℚ) * 4 = 1 by norm_num, one_smul] at h1
          rw [h1]; ext <;> simp <;> ring
        have ha_abs : (a.natAbs : ℚ) = (a : ℚ) := by
          have h1 : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha_pos.le
          have h2 : ((a.natAbs : ℤ) : ℚ) = (a : ℚ) := by rw [h1]
          simpa using h2
        have hD_ne : (D.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hD_neg.ne)
        have ha_ne : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha_pos.ne'
        have huv_orth : (u₁ : ℚ) * v₁ + 11 * u₂ * v₂ + 11 * u₃ * v₃ = 0 := by
          have h1 := hδz_re_zero
          rw [hδ_eq, hz_eq] at h1; simp at h1; linarith
        have hD_abs_ne : |(D : ℚ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hD_neg.ne)
        refine ⟨(M : ℤ) * t,
          4 * (a : ℤ) * (2 * u₁ + 11 * u₂),
          4 * (D.natAbs : ℤ) * (2 * v₁ + 11 * v₂),
          2 * (11 * (u₂ * v₃ - u₃ * v₂)) + 11 * (u₃ * v₁ - u₁ * v₃),
          ?_, ?_, ?_, ?_, rfl⟩
        · dsimp only [r₀, q₀]; push_cast; ring
        · dsimp only [r₁, q₀, M]; rw [hδ_eq]; simp [ha_abs]; field_simp [hD_abs_ne]; ring
        · dsimp only [r₂, q₀, M]; rw [hz_eq]; simp [ha_abs]; field_simp [ha_ne]; ring
        · dsimp only [r₃, q₀, M]; rw [hδ_eq, hz_eq]; simp [ha_abs]; field_simp [hD_abs_ne, ha_ne]
          linear_combination 16 * (t : ℚ) * huv_orth
      obtain ⟨B₀, B₁, B₂, B₃, hB₀, hB₁, hB₂, hB₃, hB₀_eq⟩ := hMr
      have hB_norm : B₀ ^ 2 - D * B₁ ^ 2 + a * B₂ ^ 2 - D * a * B₃ ^ 2 = (M : ℤ) ^ 2 * (t ^ 2 + 15) := by
        have h1 : nrd q₀ = (t : ℚ) ^ 2 + 15 := by simp [q₀, nrd]; ring
        have h2 := horth_re r₀ r₁ r₂ r₃
        rw [← hq₀_exp, h1] at h2
        have h3 : ((M : ℚ) * r₀) ^ 2 + (D.natAbs : ℚ) * ((M : ℚ) * r₁) ^ 2 +
            (a : ℚ) * ((M : ℚ) * r₂) ^ 2 + (D.natAbs : ℚ) * (a : ℚ) * ((M : ℚ) * r₃) ^ 2 =
            (M : ℚ) ^ 2 * ((t : ℚ) ^ 2 + 15) := by
          linear_combination -(M : ℚ) ^ 2 * h2
        rw [hB₀, hB₁, hB₂, hB₃, hD_abs_q] at h3
        exact_mod_cast (by push_cast; linear_combination h3 :
          ((B₀ ^ 2 - D * B₁ ^ 2 + a * B₂ ^ 2 - D * a * B₃ ^ 2 : ℤ) : ℚ) =
          (((M : ℤ) ^ 2 * (t ^ 2 + 15) : ℤ) : ℚ))
      -- Factor out the exact power of `2` from `(B₀, B₁, B₂, B₃)`!
      -- Since `B₀ = M * t` with `t` odd, `2 ^ (v2M + 1) ∤ B₀`!
      have hB0_ndvd : ¬ (2 : ℤ) ^ (v2M + 1) ∣ B₀ := by
        intro hdvd
        have hnat : 2 ^ (v2M + 1) ∣ B₀.natAbs := Int.natCast_dvd.mp (by simpa using hdvd)
        rw [hB₀_eq, Int.natAbs_mul, Int.natAbs_natCast] at hnat
        have hcop_t : Nat.Coprime (2 ^ (v2M + 1)) t.natAbs := by
          refine Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2t ↦ ?_)
          obtain ⟨r, hr⟩ := ht_odd
          have : (2 : ℤ) ∣ t := Int.natCast_dvd.mpr h2t
          omega
        have hM_dvd : 2 ^ (v2M + 1) ∣ M := hcop_t.dvd_of_dvd_mul_right hnat
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hM_pos.ne').mp hM_dvd
        omega
      -- Let `s` be the largest `s ≤ v2M` such that `2 ^ s` divides all four of `B₀, B₁, B₂, B₃`!
      have hs_ex : ∃ s : ℕ, s ≤ v2M ∧
          ((2 : ℤ) ^ s ∣ B₀ ∧ (2 : ℤ) ^ s ∣ B₁ ∧ (2 : ℤ) ^ s ∣ B₂ ∧ (2 : ℤ) ^ s ∣ B₃) ∧
          ¬ ((2 : ℤ) ^ (s + 1) ∣ B₀ ∧ (2 : ℤ) ^ (s + 1) ∣ B₁ ∧ (2 : ℤ) ^ (s + 1) ∣ B₂ ∧ (2 : ℤ) ^ (s + 1) ∣ B₃) := by
        let S := (Finset.range (v2M + 1)).filter (fun s ↦
          (2 : ℤ) ^ s ∣ B₀ ∧ (2 : ℤ) ^ s ∣ B₁ ∧ (2 : ℤ) ^ s ∣ B₂ ∧ (2 : ℤ) ^ s ∣ B₃)
        have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩
        let s := S.max' ⟨0, h0⟩
        have hs_mem := Finset.max'_mem S ⟨0, h0⟩
        have hs_le : s ≤ v2M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs_mem).1)
        refine ⟨s, hs_le, (Finset.mem_filter.mp hs_mem).2, fun hsucc ↦ ?_⟩
        by_cases hlt : s < v2M
        · have hs1 : s + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsucc⟩
          have := Finset.le_max' S (s + 1) hs1
          omega
        · have hseq : s = v2M := by omega
          exact hB0_ndvd (hseq ▸ hsucc.1)
      obtain ⟨s, hs_le, ⟨⟨A₀, hA₀⟩, ⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩, ⟨A₃, hA₃⟩⟩, hs_max⟩ := hs_ex
      have hA_prim : ¬ ((2 : ℤ) ∣ A₀ ∧ (2 : ℤ) ∣ A₁ ∧ (2 : ℤ) ∣ A₂ ∧ (2 : ℤ) ∣ A₃) := by
        rintro ⟨⟨a₀, rfl⟩, ⟨a₁, rfl⟩, ⟨a₂, rfl⟩, ⟨a₃, rfl⟩⟩
        exact hs_max ⟨⟨a₀, by rw [hA₀, pow_succ]; ring⟩, ⟨a₁, by rw [hA₁, pow_succ]; ring⟩,
          ⟨a₂, by rw [hA₂, pow_succ]; ring⟩, ⟨a₃, by rw [hA₃, pow_succ]; ring⟩⟩
      have hA_dvd64 : (64 : ℤ) ∣ A₀ ^ 2 - D * A₁ ^ 2 + a * A₂ ^ 2 - D * a * A₃ ^ 2 := by
        have h2s_dvd_rhs : (2 : ℤ) ^ (2 * s + 6) ∣ (M : ℤ) ^ 2 * (t ^ 2 + 15) := by
          have hpow_le : 2 * s + 6 ≤ 2 * v2M + 10 := by omega
          exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow 2 hpow_le) ht_dvd) _
        obtain ⟨q, hq⟩ := h2s_dvd_rhs
        have hfac : B₀ ^ 2 - D * B₁ ^ 2 + a * B₂ ^ 2 - D * a * B₃ ^ 2 =
            (2 : ℤ) ^ (2 * s) * (A₀ ^ 2 - D * A₁ ^ 2 + a * A₂ ^ 2 - D * a * A₃ ^ 2) := by
          rw [hA₀, hA₁, hA₂, hA₃, mul_comm 2 s, pow_mul]; ring
        rw [hfac] at hB_norm
        have hpow_split : (2 : ℤ) ^ (2 * s + 6) = (2 : ℤ) ^ (2 * s) * 64 := by
          rw [pow_add]; norm_num
        rw [hpow_split, mul_assoc] at hq
        have hne : (2 : ℤ) ^ (2 * s) ≠ 0 := pow_ne_zero _ (by norm_num)
        exact ⟨q, mul_left_cancel₀ hne (hB_norm.trans hq)⟩
      -- Apply `even_genus_dvd64_congr` to deduce `chiD hP_fund (-a) = 1`!
      have hP_cases : P = -4 ∨ P = 8 ∨ P = -8 := by
        rcases TauCeti.Multiquadratic.isPrimeDiscriminant_iff.mp hP_pd with hev | ⟨q, hq, hqodd, rfl⟩
        · exact TauCeti.Multiquadratic.isEvenPrimeDiscriminant_iff.mp hev
        · exfalso
          have hqabs : (TauCeti.Multiquadratic.oddPrimeDiscriminant q).natAbs = q :=
            TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs q
          rw [hqabs] at hkP_eq
          change q = p ^ kP at hkP_eq
          rw [hp2] at hkP_eq
          have h2q : 2 ∣ q := hkP_eq ▸ dvd_pow_self 2 (by omega)
          obtain ⟨r, hr⟩ := hqodd; obtain ⟨s, hs⟩ := h2q; omega
      have hcongr := even_genus_dvd64_congr hP_cases hD'_mod4 ha_odd hA_prim (hPD' ▸ hA_dvd64)
      have hchi_neg_a : TauTrack.S75.TwistFricke.chiD hP_fund (-a : ℤ) = 1 := by
        have hcongr_chi : ∀ (E : ℤ) [NeZero E.natAbs] (hE : Int.IsFundamentalDiscr E) (_ : P = E),
            TauTrack.S75.TwistFricke.chiD hP_fund (-a : ℤ) =
              TauTrack.S75.TwistFricke.chiD hE (-a : ℤ) := by
          rintro E _ hE rfl; rfl
        rcases hP_cases with h4 | h8 | hm8
        · have hmod4 : (-a : ℤ) % 4 = 1 := by have := hcongr.1 h4; omega
          have hE : Int.IsFundamentalDiscr (-4 : ℤ) := h4 ▸ hP_fund
          let : NeZero (-4 : ℤ).natAbs := ⟨by decide⟩
          rw [hcongr_chi (-4) hE h4, TauTrack.S75.TwistFricke.chiD,
            TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
          have hz4 : ((-a : ℤ) : ZMod (-4 : ℤ).natAbs) = (1 : ZMod (-4 : ℤ).natAbs) := by
            rw [← ZMod.intCast_mod (-a) (-4 : ℤ).natAbs]
            change (((-a : ℤ) % 4 : ℤ) : ZMod 4) = 1
            rw [hmod4]; norm_cast
          rw [hz4, map_one]; norm_num
        · have hmod8 : (-a : ℤ) % 8 = 1 ∨ (-a : ℤ) % 8 = 7 := by have := hcongr.2.1 h8; omega
          have hE : Int.IsFundamentalDiscr (8 : ℤ) := TauCeti.Multiquadratic.isPrimeDiscriminant_eight.isFundamentalDiscr
          let : NeZero (8 : ℤ).natAbs := ⟨by decide⟩
          rw [hcongr_chi 8 hE h8, TauTrack.S75.TwistFricke.chiD,
            TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
            TauCeti.Multiquadratic.fundamentalDiscriminantChar_eight]
          have hz8 : ((-a : ℤ) : ZMod 8) = 1 ∨ ((-a : ℤ) : ZMod 8) = 7 := by
            have hmod : ((-a : ℤ) : ZMod 8) = (((-a : ℤ) % (8 : ℕ) : ℤ) : ZMod 8) :=
              (ZMod.intCast_mod (-a) 8).symm
            rcases hmod8 with hm | hm
            · left; rw [hmod, show (-a : ℤ) % (8 : ℕ) = 1 from hm]; norm_num
            · right; rw [hmod, show (-a : ℤ) % (8 : ℕ) = 7 from hm]; norm_num
          rcases hz8 with hz | hz
          · rw [hz, show ZMod.χ₈ (1 : ZMod 8) = 1 by decide]; norm_num
          · rw [hz, show ZMod.χ₈ (7 : ZMod 8) = 1 by decide]; norm_num
        · have hmod8 : (-a : ℤ) % 8 = 1 ∨ (-a : ℤ) % 8 = 3 := by have := hcongr.2.2 hm8; omega
          have hE : Int.IsFundamentalDiscr (-8 : ℤ) := TauCeti.Multiquadratic.isPrimeDiscriminant_neg_eight.isFundamentalDiscr
          let : NeZero (-8 : ℤ).natAbs := ⟨by decide⟩
          rw [hcongr_chi (-8) hE hm8, TauTrack.S75.TwistFricke.chiD,
            TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
            TauCeti.Multiquadratic.fundamentalDiscriminantChar_neg_eight]
          have hz8 : ((-a : ℤ) : ZMod 8) = 1 ∨ ((-a : ℤ) : ZMod 8) = 3 := by
            have hmod : ((-a : ℤ) : ZMod 8) = (((-a : ℤ) % (8 : ℕ) : ℤ) : ZMod 8) :=
              (ZMod.intCast_mod (-a) 8).symm
            rcases hmod8 with hm | hm
            · left; rw [hmod, show (-a : ℤ) % (8 : ℕ) = 1 from hm]; norm_num
            · right; rw [hmod, show (-a : ℤ) % (8 : ℕ) = 3 from hm]; norm_num
          rcases hz8 with hz | hz
          · rw [hz, show ZMod.χ₈' (1 : ZMod 8) = 1 by decide]; norm_num
          · rw [hz, show ZMod.χ₈' (3 : ZMod 8) = 1 by decide]; norm_num
      -- From `chiD (-a) = 1` and `chiD (-a) = chiD (-11) * chiD (N(I_W))`:
      have h11_sq : (TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ)) ^ 2 = 1 :=
        chiD_sq_eq_one_of_coprime11 hP_fund (by
          rw [Int.natAbs_neg, show (11 : ℤ).natAbs = 11 by decide, hcop_P_iff, hp2]; decide)
      have hmul : TauTrack.S75.TwistFricke.chiD hP_fund (-a : ℤ) =
          TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ) *
            TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1) := by
        have : (-a : ℤ) = (-11 : ℤ) * (Ideal.absNorm I_W.1 : ℤ) := by dsimp only [a]; ring
        rw [this, Int.cast_mul, map_mul]; simp
      rw [hmul] at hchi_neg_a
      calc TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1)
          = (TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ)) ^ 2 *
              TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1) := by rw [h11_sq, one_mul]
        _ = TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ) *
              (TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ) *
                TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1)) := by ring
        _ = TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ) := by rw [hchi_neg_a, mul_one]
    · -- Odd `p ≠ 2`: use the 3 `ring` identities on `4 • δ₀` and `4 • z`!
      have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
      have hP_natAbs : P.natAbs = p := by
        rcases TauCeti.Multiquadratic.isPrimeDiscriminant_iff.mp hP_pd with hev | ⟨q, hq, _, rfl⟩
        · exfalso
          have h2P : 2 ∣ P.natAbs := by
            rcases TauCeti.Multiquadratic.isEvenPrimeDiscriminant_iff.mp hev with rfl | rfl | rfl <;> decide
          rw [hkP_eq] at h2P
          exact hp2 ((Nat.dvd_prime hp_prime).mp (Nat.prime_two.dvd_of_dvd_pow h2P) |>.resolve_left (by decide) |>.symm)
        · have hqabs : (TauCeti.Multiquadratic.oddPrimeDiscriminant q).natAbs = q :=
            TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs q
          rw [hqabs] at hkP_eq ⊢
          have hdvd : p ∣ q := hkP_eq ▸ dvd_pow_self p (by omega)
          exact ((Nat.dvd_prime hq).mp hdvd |>.resolve_left hp_prime.ne_one).symm
      obtain ⟨a, b, c', h4δ⟩ := h4_int δ₀ hδ₀_O11 hδ₀_re
      obtain ⟨d, e, f, h4z⟩ := h4_int z hz_O11 hz_re
      have habc_sum : a ^ 2 + 11 * b ^ 2 + 11 * c' ^ 2 = 16 * (D.natAbs : ℤ) := by
        have h1 : nrd ((4 : ℚ) • δ₀) = 16 * nrd δ₀ := by simp [nrd]; ring
        rw [h4δ, nrd, hδ₀_nrd] at h1; dsimp only at h1
        have hq : ((a ^ 2 + 11 * b ^ 2 + 11 * c' ^ 2 : ℤ) : ℚ) = ((16 * (D.natAbs : ℤ) : ℤ) : ℚ) := by
          rw [Int.cast_add, Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_pow, Int.cast_mul,
            Int.cast_pow, Int.cast_mul, Int.cast_ofNat, Int.cast_ofNat, Int.cast_natCast]
          linarith
        exact_mod_cast hq
      have hdef_sum : d ^ 2 + 11 * e ^ 2 + 11 * f ^ 2 = 16 * 11 * (Ideal.absNorm I_W.1 : ℤ) := by
        have h1 : nrd ((4 : ℚ) • z) = 16 * nrd z := by simp [nrd]; ring
        rw [h4z, nrd, hz_nrd] at h1; dsimp only at h1
        exact_mod_cast (by push_cast at h1 ⊢; linarith :
          ((d ^ 2 + 11 * e ^ 2 + 11 * f ^ 2 : ℤ) : ℚ) = ((16 * 11 * (Ideal.absNorm I_W.1 : ℤ) : ℤ) : ℚ))
      have horth : a * d + 11 * b * e + 11 * c' * f = 0 := by
        have hsum0 : ((4 : ℚ) • δ₀) * ((4 : ℚ) • z) + ((4 : ℚ) • z) * ((4 : ℚ) • δ₀) = 0 := by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
            smul_smul, smul_smul, ← smul_add, hδ₀_z_anti, neg_add_cancel, smul_zero]
        have hre := congrArg QuaternionAlgebra.re hsum0
        rw [h4δ, h4z] at hre; simp at hre
        exact_mod_cast (by push_cast; linarith : ((a * d + 11 * b * e + 11 * c' * f : ℤ) : ℚ) = 0)
      have hp2_ndvd_D : ¬ (p * p ∣ D.natAbs) := by
        intro hp2D
        rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨_, hsf⟩ | ⟨hmod, hsf, _⟩
        · have hsfN : Squarefree D.natAbs := Int.squarefree_natAbs.mpr hsf
          exact hp_prime.ne_one (Nat.isUnit_iff.mp (hsfN p hp2D))
        · have hsfN : Squarefree (D / 4).natAbs := Int.squarefree_natAbs.mpr hsf
          have h4D : 4 ∣ D.natAbs := Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero hmod)
          have hcop : Nat.Coprime (p * p) 4 :=
            (Nat.Coprime.mul_left ((Nat.coprime_primes hp_prime Nat.prime_two).mpr hp2)
              ((Nat.coprime_primes hp_prime Nat.prime_two).mpr hp2)).pow_right 2
          have hdiv : (D / 4).natAbs = D.natAbs / 4 := by omega
          rw [hdiv] at hsfN
          obtain ⟨k, hk⟩ := h4D
          have hp2_4 : p * p ∣ D.natAbs / 4 := by
            rw [hk, Nat.mul_div_cancel_left k (by decide : 0 < 4)]
            exact hcop.dvd_of_dvd_mul_left (hk ▸ hp2D)
          exact hp_prime.ne_one (Nat.isUnit_iff.mp (hsfN p hp2_4))
      have hnot_all : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c') := by
        rintro ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c'', rfl⟩⟩
        have hp2z : (p : ℤ) * (p : ℤ) ∣ 16 * (D.natAbs : ℤ) :=
          ⟨a' ^ 2 + 11 * b' ^ 2 + 11 * c'' ^ 2, by linarith⟩
        have hp2n : p * p ∣ 16 * D.natAbs := Int.natCast_dvd_natCast.mp (by exact_mod_cast hp2z)
        have hcop16 : Nat.Coprime (p * p) 16 :=
          (Nat.Coprime.mul_left ((Nat.coprime_primes hp_prime Nat.prime_two).mpr hp2)
            ((Nat.coprime_primes hp_prime Nat.prime_two).mpr hp2)).pow_right 4
        exact hp2_ndvd_D (hcop16.dvd_of_dvd_mul_left hp2n)
      have hcong : ∃ x y : ℤ, ¬ ((p : ℤ) ∣ x) ∧
          (p : ℤ) ∣ x ^ 2 * (16 * 11 * (Ideal.absNorm I_W.1 : ℤ)) + y ^ 2 := by
        have hpD_z : (p : ℤ) ∣ 16 * (D.natAbs : ℤ) :=
          dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_dvd_D) 16
        have hcop11 : IsCoprime (p : ℤ) 11 :=
          Int.isCoprime_iff_nat_coprime.mpr (by
            simpa using (Nat.coprime_primes hp_prime (by decide : Nat.Prime 11)).mpr hp_ne11)
        by_cases ha : (p : ℤ) ∣ a
        · by_cases hb : (p : ℤ) ∣ b
          · have hc : ¬ (p : ℤ) ∣ c' := fun hc ↦ hnot_all ⟨ha, hb, hc⟩
            refine ⟨c', a * e - b * d, hc, ?_⟩
            have hid : 11 * (c' ^ 2 * (d ^ 2 + 11 * e ^ 2 + 11 * f ^ 2) + (a * e - b * d) ^ 2) =
                (a ^ 2 + 11 * b ^ 2 + 11 * c' ^ 2) * (d ^ 2 + 11 * e ^ 2) +
                  (a * d + 11 * b * e + 11 * c' * f) * (11 * c' * f - a * d - 11 * b * e) := by ring
            rw [hdef_sum, habc_sum, horth, zero_mul, add_zero] at hid
            exact hcop11.dvd_of_dvd_mul_left (hid ▸ dvd_mul_of_dvd_left hpD_z _)
          · refine ⟨b, a * f - c' * d, hb, ?_⟩
            have hid : 11 * (b ^ 2 * (d ^ 2 + 11 * e ^ 2 + 11 * f ^ 2) + (a * f - c' * d) ^ 2) =
                (a ^ 2 + 11 * b ^ 2 + 11 * c' ^ 2) * (d ^ 2 + 11 * f ^ 2) +
                  (a * d + 11 * b * e + 11 * c' * f) * (11 * b * e - a * d - 11 * c' * f) := by ring
            rw [hdef_sum, habc_sum, horth, zero_mul, add_zero] at hid
            exact hcop11.dvd_of_dvd_mul_left (hid ▸ dvd_mul_of_dvd_left hpD_z _)
        · refine ⟨a, 11 * (b * f - c' * e), ha, ?_⟩
          have hid : a ^ 2 * (d ^ 2 + 11 * e ^ 2 + 11 * f ^ 2) + (11 * (b * f - c' * e)) ^ 2 =
              (a ^ 2 + 11 * b ^ 2 + 11 * c' ^ 2) * (11 * e ^ 2 + 11 * f ^ 2) +
                (a * d + 11 * b * e + 11 * c' * f) * (a * d - 11 * b * e - 11 * c' * f) := by ring
          rw [hdef_sum, habc_sum, horth, zero_mul, add_zero] at hid
          rw [hid]; exact dvd_mul_of_dvd_left hpD_z _
      obtain ⟨x, y, hx_ndvd, hdvd_xy⟩ := hcong
      have hmod : (((-16 * 11 * (Ideal.absNorm I_W.1 : ℤ)) * x ^ 2 : ℤ) : ZMod P.natAbs) =
          ((y ^ 2 : ℤ) : ZMod P.natAbs) := by
        rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd, hP_natAbs]
        obtain ⟨k, hk⟩ := hdvd_xy
        exact ⟨k, by linarith⟩
      have hchi_eq := congrArg (TauTrack.S75.TwistFricke.chiD hP_fund) hmod
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast,
        map_mul, map_pow] at hchi_eq
      have hx_cop : Nat.Coprime x.natAbs P.natAbs := by
        rw [hP_natAbs]; exact (hp_prime.coprime_iff_not_dvd.mpr fun h ↦ hx_ndvd (Int.natCast_dvd.mpr h)).symm
      have h2_cop : Nat.Coprime (2 : ℤ).natAbs P.natAbs := by
        rw [hP_natAbs]; exact (Nat.coprime_primes Nat.prime_two hp_prime).mpr (Ne.symm hp2)
      have h11_cop : Nat.Coprime (11 : ℤ).natAbs P.natAbs := by
        rw [hP_natAbs]; exact (Nat.coprime_primes (by decide : Nat.Prime 11) hp_prime).mpr (Ne.symm hp_ne11)
      have hy_cop : Nat.Coprime y.natAbs P.natAbs := by
        rw [hP_natAbs]
        refine (hp_prime.coprime_iff_not_dvd.mpr fun hy ↦ ?_).symm
        have hy_z : (p : ℤ) ∣ y := Int.natCast_dvd.mpr hy
        have hprod_dvd : (p : ℤ) ∣ x ^ 2 * (16 * 11 * (Ideal.absNorm I_W.1 : ℤ)) := by
          obtain ⟨k, hk⟩ := hdvd_xy
          obtain ⟨r, rfl⟩ := hy_z
          exact ⟨k - (p : ℤ) * r ^ 2, by linarith⟩
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
        rcases hp_int.dvd_or_dvd hprod_dvd with hx2 | h16N
        · rcases hp_int.dvd_or_dvd (by simpa [sq] using hx2) with hx' | hx' <;> exact hx_ndvd hx'
        · rcases hp_int.dvd_or_dvd h16N with h16_11 | hN
          · rcases hp_int.dvd_or_dvd h16_11 with h16 | h11
            · have h16' : p ∣ 16 := Int.natCast_dvd_natCast.mp h16
              exact hp2 ((Nat.dvd_prime Nat.prime_two).mp (hp_prime.dvd_of_dvd_pow (show p ∣ 2 ^ 4 from h16')) |>.resolve_left hp_prime.ne_one)
            · have h11' : p ∣ 11 := Int.natCast_dvd_natCast.mp h11
              exact hp_ne11 ((Nat.dvd_prime (by decide : Nat.Prime 11)).mp h11' |>.resolve_left hp_prime.ne_one)
          · have hN' : p ∣ Ideal.absNorm I_W.1 := Int.natCast_dvd_natCast.mp hN
            exact hp_prime.ne_one (Nat.eq_one_of_dvd_one (hIW_cop.symm ▸ Nat.dvd_gcd dvd_rfl hN'))
      have hx_sq : (TauTrack.S75.TwistFricke.chiD hP_fund x) ^ 2 = 1 := chiD_sq_eq_one_of_coprime11 hP_fund hx_cop
      have hy_sq : (TauTrack.S75.TwistFricke.chiD hP_fund y) ^ 2 = 1 := chiD_sq_eq_one_of_coprime11 hP_fund hy_cop
      have h4_sq : (TauTrack.S75.TwistFricke.chiD hP_fund (4 : ℤ)) ^ 2 = 1 :=
        chiD_sq_eq_one_of_coprime11 hP_fund (by simpa using h2_cop.pow_left 2)
      have hneg11_sq : (TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ)) ^ 2 = 1 :=
        chiD_sq_eq_one_of_coprime11 hP_fund (by simpa [Int.natAbs_neg] using h11_cop)
      have h16_eq : TauTrack.S75.TwistFricke.chiD hP_fund (-16 * 11 : ℤ) =
          TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ) := by
        have : (-16 * 11 : ℤ) = (4 : ℤ) ^ 2 * (-11 : ℤ) := by norm_num
        rw [this, Int.cast_mul, Int.cast_pow, map_mul, map_pow]
        have : TauTrack.S75.TwistFricke.chiD hP_fund ((4 : ℤ) : ZMod P.natAbs) ^ 2 = 1 := h4_sq
        rw [this, one_mul]
      have hprod1 : TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ) *
          TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1) = 1 := by
        have h1 : TauTrack.S75.TwistFricke.chiD hP_fund (-16 * 11 : ℤ) *
            TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1) *
            (TauTrack.S75.TwistFricke.chiD hP_fund x) ^ 2 =
            (TauTrack.S75.TwistFricke.chiD hP_fund y) ^ 2 := by
          have h16m : TauTrack.S75.TwistFricke.chiD hP_fund (-16 * 11 : ℤ) =
              TauTrack.S75.TwistFricke.chiD hP_fund (-16 : ℤ) *
              TauTrack.S75.TwistFricke.chiD hP_fund (11 : ℤ) := by
            rw [Int.cast_mul, map_mul]
          rw [h16m]
          simpa [map_neg, map_ofNat] using hchi_eq
        rw [h16_eq, hx_sq, hy_sq, mul_one] at h1; exact h1
      calc TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1)
          = (TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ)) ^ 2 *
              TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1) := by rw [hneg11_sq, one_mul]
        _ = TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ) *
              (TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ) *
                TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I_W.1)) := by ring
        _ = TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ) := by rw [hprod1, mul_one]
  rw [← hIW_cls, genusChar_mk0_eq_chiD11 hD_neg hD_fund hP I_W hIW_cop, hchi_IW_eq]

private lemma monoidHom_prod_apply11 {α G H : Type*} [CommGroup G] [CommGroup H]
    (s : Finset α) (f : α → G →* H) (x : G) :
    (∏ a ∈ s, f a) x = ∏ a ∈ s, f a x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.prod_insert ha, ih]

private lemma isSquare_iff_forall_genusChar_eq_one11 {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    IsSquare A ↔ ∀ P (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund),
      GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) A = 1 := by
  have hsum := GrossGenus.sum_genusCharClassGroup_powerset_eq hD_neg hD_fund A
  have hprod : ∑ S ∈ (GrossGenus.primeDiscrsOf hD_fund).powerset,
      (if hS : S ⊆ GrossGenus.primeDiscrsOf hD_fund then
        (GrossGenus.genusCharClassGroup hD_neg hD_fund hS A : ℂ) else 0) =
      ∏ P ∈ GrossGenus.primeDiscrsOf hD_fund,
        (1 + if hP : P ∈ GrossGenus.primeDiscrsOf hD_fund then
          (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) A : ℂ) else 0) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hS' := Finset.mem_powerset.mp hS
    rw [dite_eq_left hS', GrossGenus.genusCharClassGroup_eq_prod_singleton hD_neg hD_fund hS',
      monoidHom_prod_apply11, Units.coe_prod, Int.cast_prod, ← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun P _ ↦ by rw [dite_eq_left (hS' P.2)]
  rw [hprod] at hsum
  constructor
  · intro hsq P hP
    rw [ite_eq_left hsq] at hsum
    by_contra hne
    have hm1 : GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) A = -1 := by
      rcases Int.units_eq_one_or (GrossGenus.genusCharClassGroup hD_neg hD_fund
        (Finset.singleton_subset_iff.mpr hP) A) with h1 | hm1
      · exact absurd h1 hne
      · exact hm1
    have h0 : ∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund,
        (1 + if hQ : Q ∈ GrossGenus.primeDiscrsOf hD_fund then
          (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hQ) A : ℂ) else 0) = 0 := by
      refine Finset.prod_eq_zero hP ?_
      rw [dite_eq_left hP, hm1]; norm_num
    rw [h0] at hsum
    exact pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0) hsum.symm
  · intro hall
    have h2t : ∏ P ∈ GrossGenus.primeDiscrsOf hD_fund,
        (1 + if hP : P ∈ GrossGenus.primeDiscrsOf hD_fund then
          (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) A : ℂ) else 0) =
        (2 : ℂ) ^ (GrossGenus.primeDiscrsOf hD_fund).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun P hP ↦ ?_
      rw [dite_eq_left hP, hall P hP]; norm_num
    rw [h2t] at hsum
    by_contra hnsq
    rw [ite_eq_right hnsq] at hsum
    exact pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0) hsum

set_option maxHeartbeats 800000 in
open Classical in
private lemma grossTraceInterior_11_eq_sum_classPairs {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {m : ℕ} (_hm : 0 < m) :
    let K := QuadraticAlgebra ℚ (D : ℚ) 0
    let C_W := CW11 hD_neg hD_fund hχ11
    GrossTraceLocal.grossTraceInterior 11 hD_fund m =
      ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ 11 ∣ m * D.natAbs - n₁),
        let n₂ := (m * D.natAbs - n₁) / 11
        let T := (GrossGenus.primeDiscrsOf hD_fund).filter (fun P ↦ GrossTraceLocal.primeOfPrimeDiscr P ∣ n₁)
        (2 : ℂ) ^ T.card *
          ∑ C₁ : ClassGroup (𝓞 K), ∑ C₂ : ClassGroup (𝓞 K),
            if IsSquare (C₁ * C₂ * C_W) then
              (GrossGenus.idealClassCount C₁ n₁ : ℂ) * (GrossGenus.idealClassCount C₂ n₂ : ℂ)
            else 0 := by
  classical
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let C_W := CW11 hD_neg hD_fund hχ11
  dsimp only [GrossTraceLocal.grossTraceInterior]
  refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn₁
  set n₂ := (m * D.natAbs - n₁) / 11
  have hn12_eq : n₁ + 11 * n₂ = m * D.natAbs := by
    have hmul : 11 * n₂ = m * D.natAbs - n₁ := Nat.mul_div_cancel' hn₁.2
    omega
  set T := (GrossGenus.primeDiscrsOf hD_fund).filter (fun P ↦ GrossTraceLocal.primeOfPrimeDiscr P ∣ n₁)
  have hpow_eq : (GrossGenus.primeDiscrsOf hD_fund).powerset.filter
      (fun S ↦ ∀ P ∈ S, GrossTraceLocal.primeOfPrimeDiscr P ∣ n₁) = T.powerset := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, T]
    constructor
    · rintro ⟨hS, hall⟩ P hPS; exact Finset.mem_filter.mpr ⟨hS hPS, hall P hPS⟩
    · intro hS
      exact ⟨fun P hPS ↦ (Finset.mem_filter.mp (hS hPS)).1,
        fun P hPS ↦ (Finset.mem_filter.mp (hS hPS)).2⟩
  rw [hpow_eq]
  have hS_term : ∀ S ∈ T.powerset,
      (if hS : S ⊆ GrossGenus.primeDiscrsOf hD_fund then
        let D₁ := ∏ P ∈ S, P
        let D₂ := ∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund \ S, Q
        letI : NeZero D₁.natAbs :=
          GrossGenus.neZero_natAbs_of_isFundamentalDiscr (GrossGenus.isFundamentalDiscr_prod_subset hD_fund hS)
        letI : NeZero D₂.natAbs :=
          GrossGenus.neZero_natAbs_of_isFundamentalDiscr
            (GrossGenus.isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset)
        TauTrack.S75.TwistFricke.chiD (GrossGenus.isFundamentalDiscr_prod_subset hD_fund hS) (-(11 : ℕ) : ℤ) *
          GrossGenus.rGenus D₁ D₂ (GrossGenus.isFundamentalDiscr_prod_subset hD_fund hS)
            (GrossGenus.isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset) n₁ *
          GrossGenus.rGenus D₁ D₂ (GrossGenus.isFundamentalDiscr_prod_subset hD_fund hS)
            (GrossGenus.isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset) n₂
      else 0) =
      ∑ C₁ : ClassGroup (𝓞 K), ∑ C₂ : ClassGroup (𝓞 K),
        (GrossGenus.idealClassCount C₁ n₁ : ℂ) * (GrossGenus.idealClassCount C₂ n₂ : ℂ) *
          (if hS : S ⊆ GrossGenus.primeDiscrsOf hD_fund then
            (GrossGenus.genusCharClassGroup hD_neg hD_fund hS (C₁ * C₂ * C_W) : ℂ) else 0) := by
    intro S hST
    have hS : S ⊆ GrossGenus.primeDiscrsOf hD_fund := (Finset.mem_powerset.mp hST).trans (Finset.filter_subset _ _)
    rw [dite_eq_left hS]
    simp_rw [dite_eq_left hS]
    have hchi_CW : let D₁ := ∏ P ∈ S, P
        letI : NeZero D₁.natAbs :=
          GrossGenus.neZero_natAbs_of_isFundamentalDiscr (GrossGenus.isFundamentalDiscr_prod_subset hD_fund hS)
        TauTrack.S75.TwistFricke.chiD (GrossGenus.isFundamentalDiscr_prod_subset hD_fund hS) (-11 : ℤ) =
          (GrossGenus.genusCharClassGroup hD_neg hD_fund hS C_W : ℂ) := by
      have hind : ∀ (S₀ : Finset ℤ) (hS₀ : S₀ ⊆ GrossGenus.primeDiscrsOf hD_fund),
          let D₁ := ∏ P ∈ S₀, P
          letI : NeZero D₁.natAbs :=
            GrossGenus.neZero_natAbs_of_isFundamentalDiscr (GrossGenus.isFundamentalDiscr_prod_subset hD_fund hS₀)
          TauTrack.S75.TwistFricke.chiD (GrossGenus.isFundamentalDiscr_prod_subset hD_fund hS₀) (-11 : ℤ) =
            (GrossGenus.genusCharClassGroup hD_neg hD_fund hS₀ C_W : ℂ) := by
        intro S₀
        induction S₀ using Finset.induction with
        | empty =>
          intro hS₀
          dsimp only
          rw [GrossGenus.genusCharClassGroup_eq_prod_singleton hD_neg hD_fund hS₀]
          simp only [Finset.univ_eq_empty, Finset.prod_empty, MonoidHom.one_apply, Units.val_one, Int.cast_one]
          have h1 : (∏ P ∈ (∅ : Finset ℤ), P) = 1 := Finset.prod_empty
          have hcongr : ∀ (E : ℤ) [NeZero E.natAbs] (hE : Int.IsFundamentalDiscr E) (_ : E = 1),
              TauTrack.S75.TwistFricke.chiD hE (-11 : ℤ) = 1 := by
            rintro E _ hE rfl
            rw [TauTrack.S75.TwistFricke.chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
            simp [DirichletCharacter.modOne_eq_one']
          exact hcongr _ _ h1
        | @insert P S₀ hP_not ih =>
          intro hS₀
          have hP : P ∈ GrossGenus.primeDiscrsOf hD_fund := hS₀ (Finset.mem_insert_self P S₀)
          have hS₀' : S₀ ⊆ GrossGenus.primeDiscrsOf hD_fund := (Finset.subset_insert P S₀).trans hS₀
          have hP_fund := (GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP).isFundamentalDiscr
          have hS₀_fund := GrossGenus.isFundamentalDiscr_prod_subset hD_fund hS₀'
          have hcop : IsCoprime P (∏ Q ∈ S₀, Q) := by
            refine IsCoprime.prod_right fun Q hQ ↦ ?_
            exact GrossGenus.isCoprime_of_mem_primeDiscrsOf hD_fund hP (hS₀' hQ) (fun heq ↦ hP_not (heq ▸ hQ))
          have hprod : ∏ Q ∈ insert P S₀, Q = P * ∏ Q ∈ S₀, Q := Finset.prod_insert hP_not
          let : NeZero P.natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr hP_fund
          let : NeZero (∏ Q ∈ S₀, Q).natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr hS₀_fund
          have hchi_mul : TauTrack.S75.TwistFricke.chiD (GrossGenus.isFundamentalDiscr_prod_subset hD_fund hS₀) (-11 : ℤ) =
              TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ) *
                TauTrack.S75.TwistFricke.chiD hS₀_fund (-11 : ℤ) := by
            have hmul := TauCeti.Multiquadratic.fundamentalDiscriminantChar_mul hP_fund hS₀_fund hcop (-11 : ℤ)
            have hcongr : TauCeti.Multiquadratic.fundamentalDiscriminantChar (∏ Q ∈ insert P S₀, Q)
                (GrossGenus.isFundamentalDiscr_prod_subset hD_fund hS₀) (-11 : ℤ) =
                TauCeti.Multiquadratic.fundamentalDiscriminantChar (P * ∏ Q ∈ S₀, Q)
                  (hP_fund.mul hS₀_fund hcop) (-11 : ℤ) := by
              have : ∀ (E₁ E₂ : ℤ) (h₁ : Int.IsFundamentalDiscr E₁) (h₂ : Int.IsFundamentalDiscr E₂)
                  (_ : E₁ = E₂),
                  TauCeti.Multiquadratic.fundamentalDiscriminantChar E₁ h₁ (-11 : ℤ) =
                  TauCeti.Multiquadratic.fundamentalDiscriminantChar E₂ h₂ (-11 : ℤ) := by
                rintro E₁ E₂ h₁ h₂ rfl; rfl
              exact this _ _ _ _ hprod
            rw [TauTrack.S75.TwistFricke.chiD, TauTrack.S75.TwistFricke.chiD, TauTrack.S75.TwistFricke.chiD,
              TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
              TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
              TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply, hcongr, hmul, Int.cast_mul]
          rw [hchi_mul, ih hS₀', ← genusChar_CW11_eq_chiD_neg11 hD_neg hD_fund hχ11 hP]
          rw [GrossGenus.genusCharClassGroup_eq_prod_singleton hD_neg hD_fund hS₀,
            GrossGenus.genusCharClassGroup_eq_prod_singleton hD_neg hD_fund hS₀',
            monoidHom_prod_apply11, monoidHom_prod_apply11,
            Units.coe_prod, Units.coe_prod, Int.cast_prod, Int.cast_prod]
          have h1 : ∏ x ∈ insert P S₀,
              (if hx : x ∈ GrossGenus.primeDiscrsOf hD_fund then
                (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hx) C_W : ℂ) else 1) =
              (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) C_W : ℂ) *
              ∏ x ∈ S₀,
                (if hx : x ∈ GrossGenus.primeDiscrsOf hD_fund then
                  (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hx) C_W : ℂ) else 1) := by
            rw [Finset.prod_insert hP_not, dite_eq_left hP]
          have h2 : ∏ x : ↥(insert P S₀),
              (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr (hS₀ x.2)) C_W : ℂ) =
              ∏ x ∈ insert P S₀,
                (if hx : x ∈ GrossGenus.primeDiscrsOf hD_fund then
                  (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hx) C_W : ℂ) else 1) := by
            rw [← Finset.prod_coe_sort (insert P S₀)]
            refine Finset.prod_congr rfl fun x _ ↦ by rw [dite_eq_left (hS₀ x.2)]
          have h3 : ∏ x : ↥S₀,
              (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr (hS₀' x.2)) C_W : ℂ) =
              ∏ x ∈ S₀,
                (if hx : x ∈ GrossGenus.primeDiscrsOf hD_fund then
                  (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hx) C_W : ℂ) else 1) := by
            rw [← Finset.prod_coe_sort S₀]
            refine Finset.prod_congr rfl fun x _ ↦ by rw [dite_eq_left (hS₀' x.2)]
          rw [h2, h3, h1]
      exact hind S hS
    dsimp only at hchi_CW
    rw [show (-(11 : ℕ) : ℤ) = (-11 : ℤ) by norm_num]
    rw [hchi_CW, ← GrossGenus.sum_genusChar_idealClassCount_eq_rGenus hD_neg hD_fund hS n₁,
      ← GrossGenus.sum_genusChar_idealClassCount_eq_rGenus hD_neg hD_fund hS n₂]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C₁ _ ↦ Finset.sum_congr rfl fun C₂ _ ↦ ?_
    simp only [map_mul, Units.val_mul, Int.cast_mul]
    ring
  rw [Finset.sum_congr rfl hS_term]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := T.powerset)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun C₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun C₂ _ ↦ ?_
  rw [← Finset.mul_sum]
  have hprod_T : ∑ S ∈ T.powerset,
      (if hS : S ⊆ GrossGenus.primeDiscrsOf hD_fund then
        (GrossGenus.genusCharClassGroup hD_neg hD_fund hS (C₁ * C₂ * C_W) : ℂ) else 0) =
      ∏ P ∈ T, (1 + if hP : P ∈ GrossGenus.primeDiscrsOf hD_fund then
        (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_W) : ℂ) else 0) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S hST ↦ ?_
    have hS : S ⊆ GrossGenus.primeDiscrsOf hD_fund := (Finset.mem_powerset.mp hST).trans (Finset.filter_subset _ _)
    rw [dite_eq_left hS, GrossGenus.genusCharClassGroup_eq_prod_singleton hD_neg hD_fund hS,
      monoidHom_prod_apply11, Units.coe_prod, Int.cast_prod, ← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun P _ ↦ by rw [dite_eq_left (hS P.2)]
  rw [hprod_T]
  by_cases hzero : GrossGenus.idealClassCount C₁ n₁ = 0 ∨ GrossGenus.idealClassCount C₂ n₂ = 0
  · rcases hzero with h | h <;> simp [h]
  · push Not at hzero
    obtain ⟨h1_ne, h2_ne⟩ := hzero
    obtain ⟨I₁, hI₁⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h1_ne)
    obtain ⟨I₂, hI₂⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h2_ne)
    have hI₁_norm : Ideal.absNorm I₁.1 = n₁ := Ideal.mem_absNormFiber.mp (Finset.mem_filter.mp hI₁).1
    have hI₁_cls : ClassGroup.mk0 I₁ = C₁ := (Finset.mem_filter.mp hI₁).2
    have hI₂_norm : Ideal.absNorm I₂.1 = n₂ := Ideal.mem_absNormFiber.mp (Finset.mem_filter.mp hI₂).1
    have hI₂_cls : ClassGroup.mk0 I₂ = C₂ := (Finset.mem_filter.mp hI₂).2
    have hnotT_one : ∀ P (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund), P ∉ T →
        GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_W) = 1 := by
      intro P hP hP_notT
      obtain ⟨hp_prime, ⟨kP, hkP1, hkP_eq⟩, hP_dvd_D, hp_dvd_D, hcop_P_iff, hp_ne11⟩ :=
        primeDiscrsOf_props11 hD_neg hD_fund hχ11 hP
      have hP_fund := (GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP).isFundamentalDiscr
      let : NeZero P.natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr hP_fund
      have hp_ndvd_n1 : ¬ GrossTraceLocal.primeOfPrimeDiscr P ∣ n₁ := fun h ↦ hP_notT (Finset.mem_filter.mpr ⟨hP, h⟩)
      have hcop_n1 : Nat.Coprime n₁ (GrossTraceLocal.primeOfPrimeDiscr P) :=
        (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_n1).symm
      have hp_ndvd_n2 : ¬ GrossTraceLocal.primeOfPrimeDiscr P ∣ n₂ := by
        intro h2
        have hpn1 : GrossTraceLocal.primeOfPrimeDiscr P ∣ n₁ := by
          have h1 : GrossTraceLocal.primeOfPrimeDiscr P ∣ m * D.natAbs := dvd_mul_of_dvd_right hp_dvd_D m
          have h2' : GrossTraceLocal.primeOfPrimeDiscr P ∣ 11 * n₂ := dvd_mul_of_dvd_right h2 11
          rw [← hn12_eq] at h1
          exact (Nat.dvd_add_left h2').mp h1
        exact hp_ndvd_n1 hpn1
      have hcop_n2 : Nat.Coprime n₂ (GrossTraceLocal.primeOfPrimeDiscr P) :=
        (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_n2).symm
      have hval_c : (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP)
          (C₁ * C₂ * C_W) : ℂ) = 1 := by
        rw [map_mul, map_mul, Units.val_mul, Units.val_mul, Int.cast_mul, Int.cast_mul,
          ← hI₁_cls, ← hI₂_cls,
          genusChar_mk0_eq_chiD11 hD_neg hD_fund hP I₁ (hI₁_norm ▸ hcop_n1),
          genusChar_mk0_eq_chiD11 hD_neg hD_fund hP I₂ (hI₂_norm ▸ hcop_n2),
          genusChar_CW11_eq_chiD_neg11 hD_neg hD_fund hχ11 hP, hI₁_norm, hI₂_norm]
        -- `n₁ + 11 * n₂ = m * |D| ≡ 0 (mod P.natAbs)` ⇒ `n₁ ≡ -11 * n₂ (mod P.natAbs)`!
        have hP_dvd_mn : P.natAbs ∣ m * D.natAbs :=
          dvd_mul_of_dvd_right (Int.natAbs_dvd_natAbs.mpr hP_dvd_D) m
        have hmod : (((-11 : ℤ) * (n₂ : ℤ) : ℤ) : ZMod P.natAbs) = ((n₁ : ℤ) : ZMod P.natAbs) := by
          rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
          obtain ⟨q, hq⟩ := hP_dvd_mn
          refine ⟨(q : ℤ), ?_⟩
          have h1 : (n₁ : ℤ) + 11 * (n₂ : ℤ) = (P.natAbs : ℤ) * (q : ℤ) := by exact_mod_cast (hn12_eq.trans hq)
          linarith
        have hchi_eq := congrArg (TauTrack.S75.TwistFricke.chiD hP_fund) hmod
        simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast, map_mul] at hchi_eq
        have hn1_sq : (TauTrack.S75.TwistFricke.chiD hP_fund (n₁ : ℤ)) ^ 2 = 1 :=
          chiD_sq_eq_one_of_coprime11 hP_fund (by rw [Int.natAbs_natCast, hcop_P_iff]; exact hcop_n1)
        calc TauTrack.S75.TwistFricke.chiD hP_fund (n₁ : ℕ) *
              TauTrack.S75.TwistFricke.chiD hP_fund (n₂ : ℕ) *
              TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ)
            = TauTrack.S75.TwistFricke.chiD hP_fund (n₁ : ℕ) *
                (TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ) *
                  TauTrack.S75.TwistFricke.chiD hP_fund (n₂ : ℕ)) := by ring
          _ = (TauTrack.S75.TwistFricke.chiD hP_fund (n₁ : ℤ)) ^ 2 := by
              have hchi_eq' : TauTrack.S75.TwistFricke.chiD hP_fund (-11 : ℤ) *
                  TauTrack.S75.TwistFricke.chiD hP_fund (n₂ : ℕ) =
                  TauTrack.S75.TwistFricke.chiD hP_fund (n₁ : ℕ) := by
                simpa [map_neg, map_ofNat] using hchi_eq
              rw [hchi_eq']; simp [sq]
          _ = 1 := hn1_sq
      rcases Int.units_eq_one_or (GrossGenus.genusCharClassGroup hD_neg hD_fund
          (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_W)) with h1 | hm1
      · exact h1
      · rw [hm1] at hval_c; norm_num at hval_c
    by_cases hsq : IsSquare (C₁ * C₂ * C_W)
    · rw [ite_eq_left hsq]
      have hall1 := (isSquare_iff_forall_genusChar_eq_one11 hD_neg hD_fund (C₁ * C₂ * C_W)).mp hsq
      have hprod2 : ∏ P ∈ T, (1 + if hP : P ∈ GrossGenus.primeDiscrsOf hD_fund then
          (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_W) : ℂ) else 0) =
          (2 : ℂ) ^ T.card := by
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun P hPT ↦ ?_
        have hP := (Finset.mem_filter.mp hPT).1
        rw [dite_eq_left hP, hall1 P hP]; norm_num
      rw [hprod2]; ring
    · rw [ite_eq_right hsq, mul_zero]
      have hex_ne : ∃ P, ∃ hP : P ∈ GrossGenus.primeDiscrsOf hD_fund,
          GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_W) ≠ 1 := by
        by_contra hall
        push Not at hall
        exact hsq ((isSquare_iff_forall_genusChar_eq_one11 hD_neg hD_fund (C₁ * C₂ * C_W)).mpr hall)
      obtain ⟨P, hP, hP_ne1⟩ := hex_ne
      have hPT : P ∈ T := by
        by_contra hnotT
        exact hP_ne1 (hnotT_one P hP hnotT)
      have hm1 : GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_W) = -1 := by
        rcases Int.units_eq_one_or (GrossGenus.genusCharClassGroup hD_neg hD_fund
          (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_W)) with h1 | hm1
        · exact absurd h1 hP_ne1
        · exact hm1
      have hprod0 : ∏ Q ∈ T, (1 + if hQ : Q ∈ GrossGenus.primeDiscrsOf hD_fund then
          (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hQ) (C₁ * C₂ * C_W) : ℂ) else 0) = 0 := by
        refine Finset.prod_eq_zero hPT ?_
        rw [dite_eq_left hP, hm1]; norm_num
      rw [hprod0, mul_zero]

/-! ### Section 5b: CRT gluing, mod-16 isomorphism, and local gluing -/

private lemma nrd_star_B11 (x : B11) : nrd (star x) = nrd x := by simp [nrd]

private lemma dvd_of_mem_primeDiscrsOf11 {D : ℤ} (hD_fund : Int.IsFundamentalDiscr D)
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund) : P ∣ D := by
  rw [← GrossGenus.primeDiscrsOf_prod hD_fund]
  exact Finset.dvd_prod_of_mem _ hP

/-- Coordinate isomorphism `bimod11 i j ≃+ (Fin 4 → ℤ)` for every `(i, j)`. -/
private noncomputable def bimod11CoordEquiv (i j : Bool) : bimod11 i j ≃+ (Fin 4 → ℤ) :=
  match i, j with
  | false, false =>
      (AddEquiv.ofBijective
        ({ toFun := fun w : Fin 4 → ℤ ↦ ⟨ofCoord basisO1 w, ⟨w, rfl⟩⟩
           map_zero' := Subtype.ext (by ext <;> simp [TauTrack.GrossZagier.ofCoord_O1])
           map_add' := fun a b ↦ Subtype.ext (by ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring) } :
          (Fin 4 → ℤ) →+ bimod11 false false)
        ⟨fun _ _ h ↦ ofCoord_O1_injective (congrArg Subtype.val h),
         fun ⟨_, w, hw⟩ ↦ ⟨w, Subtype.ext hw⟩⟩).symm
  | false, true =>
      (AddEquiv.ofBijective
        ({ toFun := fun w : Fin 4 → ℤ ↦ ⟨ofCoord basisI12_11 w, ⟨w, rfl⟩⟩
           map_zero' := Subtype.ext (by ext <;> simp [ofCoord_I12_11])
           map_add' := fun a b ↦ Subtype.ext (by ext <;> simp [ofCoord_I12_11] <;> ring) } :
          (Fin 4 → ℤ) →+ bimod11 false true)
        ⟨fun _ _ h ↦ ofCoord_I12_11_injective (congrArg Subtype.val h),
         fun ⟨_, w, hw⟩ ↦ ⟨w, Subtype.ext hw⟩⟩).symm
  | true, false =>
      (AddEquiv.ofBijective
        ({ toFun := fun w : Fin 4 → ℤ ↦ ⟨star (ofCoord basisI12_11 w), ⟨ofCoord basisI12_11 w, ⟨w, rfl⟩, rfl⟩⟩
           map_zero' := Subtype.ext (by ext <;> simp [ofCoord_I12_11])
           map_add' := fun a b ↦ Subtype.ext (by ext <;> simp [ofCoord_I12_11] <;> ring) } :
          (Fin 4 → ℤ) →+ bimod11 true false)
        ⟨fun a b h ↦ ofCoord_I12_11_injective (star_injective (congrArg Subtype.val h)),
         fun ⟨_, _, ⟨w, rfl⟩, h⟩ ↦ ⟨w, Subtype.ext h⟩⟩).symm
  | true, true =>
      (AddEquiv.ofBijective
        ({ toFun := fun w : Fin 4 → ℤ ↦ ⟨ofCoord basisO2 w, ⟨w, rfl⟩⟩
           map_zero' := Subtype.ext (by ext <;> simp [TauTrack.GrossZagier.ofCoord_O2])
           map_add' := fun a b ↦ Subtype.ext (by ext <;> simp [TauTrack.GrossZagier.ofCoord_O2] <;> ring) } :
          (Fin 4 → ℤ) →+ bimod11 true true)
        ⟨fun _ _ h ↦ ofCoord_O2_injective (congrArg Subtype.val h),
         fun ⟨_, w, hw⟩ ↦ ⟨w, Subtype.ext hw⟩⟩).symm

/-- Divisibility by `k : ℤ` in `bimod11 i j` is equivalent to `k ∣ coord r` for all `r : Fin 4`. -/
private lemma exists_zsmul_bimod11_iff (i j : Bool) (x : bimod11 i j) (k : ℤ) :
    (∃ z ∈ bimod11 i j, x.1 = k • z) ↔ ∀ r : Fin 4, k ∣ bimod11CoordEquiv i j x r := by
  constructor
  · rintro ⟨z, hz, hx⟩ r
    have h1 : x = k • (⟨z, hz⟩ : bimod11 i j) := Subtype.ext hx
    have h2 := congrArg (fun u ↦ bimod11CoordEquiv i j u r) h1
    rw [map_zsmul, Pi.smul_apply, smul_eq_mul] at h2
    exact ⟨bimod11CoordEquiv i j ⟨z, hz⟩ r, h2⟩
  · intro h
    choose q hq using h
    refine ⟨((bimod11CoordEquiv i j).symm q).1, ((bimod11CoordEquiv i j).symm q).2, ?_⟩
    have h1 : x = k • (bimod11CoordEquiv i j).symm q := by
      apply (bimod11CoordEquiv i j).injective
      ext r
      rw [map_zsmul, Pi.smul_apply, smul_eq_mul, AddEquiv.apply_symm_apply]
      exact hq r
    exact congrArg Subtype.val h1

/-- CRT for `bimod11 i j`: divisibility by `D` is equivalent to divisibility by every prime
discriminant `P ∈ primeDiscrsOf hD_fund`. -/
private lemma bimod11_div_D_iff_forall_primeDiscr {D : ℤ} (hD_fund : Int.IsFundamentalDiscr D)
    {i j : Bool} {x : B11} (hx : x ∈ bimod11 i j) :
    (∃ z ∈ bimod11 i j, x = D • z) ↔
      ∀ P ∈ GrossGenus.primeDiscrsOf hD_fund, ∃ z ∈ bimod11 i j, x = P • z := by
  rw [exists_zsmul_bimod11_iff i j ⟨x, hx⟩ D]
  simp_rw [exists_zsmul_bimod11_iff i j ⟨x, hx⟩]
  have hprod_dvd : ∀ (S : Finset ℤ), S ⊆ GrossGenus.primeDiscrsOf hD_fund →
      ∀ c : ℤ, (∏ P ∈ S, P) ∣ c ↔ ∀ P ∈ S, P ∣ c := by
    intro S
    induction S using Finset.induction with
    | empty => intro _ c; simp
    | @insert P S₀ hP_not ih =>
      intro hS c
      have hP : P ∈ GrossGenus.primeDiscrsOf hD_fund := hS (Finset.mem_insert_self P S₀)
      have hS₀ : S₀ ⊆ GrossGenus.primeDiscrsOf hD_fund := (Finset.subset_insert P S₀).trans hS
      have hcop : IsCoprime P (∏ Q ∈ S₀, Q) := by
        refine IsCoprime.prod_right fun Q hQ ↦ ?_
        exact GrossGenus.isCoprime_of_mem_primeDiscrsOf hD_fund hP (hS₀ hQ) (fun heq ↦ hP_not (heq ▸ hQ))
      have hmul_dvd : P * (∏ Q ∈ S₀, Q) ∣ c ↔ P ∣ c ∧ (∏ Q ∈ S₀, Q) ∣ c :=
        ⟨fun h ↦ ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
         fun ⟨h1, h2⟩ ↦ IsCoprime.mul_dvd hcop h1 h2⟩
      rw [Finset.prod_insert hP_not, hmul_dvd, ih hS₀]
      simp [Finset.mem_insert]
  have hD_eq : D = ∏ P ∈ GrossGenus.primeDiscrsOf hD_fund, P :=
    (GrossGenus.primeDiscrsOf_prod hD_fund).symm
  constructor
  · intro h P hP r
    exact (hprod_dvd _ (Finset.Subset.refl _) (bimod11CoordEquiv i j ⟨x, hx⟩ r)).mp (hD_eq ▸ h r) P hP
  · intro h r
    rw [hD_eq]
    exact (hprod_dvd _ (Finset.Subset.refl _) (bimod11CoordEquiv i j ⟨x, hx⟩ r)).mpr (fun P hP ↦ h P hP r)

/-- Exact bimodule scaling factor `sBimod11 i j = 2` if `i = true, j = false`, else `1`. -/
private def sBimod11 (i j : Bool) : ℚ := if i && !j then 2 else 1

private lemma sBimod11_ne_zero (i j : Bool) : sBimod11 i j ≠ 0 := by
  cases i <;> cases j <;> simp [sBimod11]

/-- For every `i, j : Bool`, `sBimod11 i j • v ∈ bimod11 i j ↔ ∀ a ∈ R11 i, a * v ∈ R11 j`. -/
private lemma mem_bimod11_iff_R11_mul (i j : Bool) (v : B11) :
    sBimod11 i j • v ∈ bimod11 i j ↔ ∀ a ∈ R11 i, a * v ∈ R11 j := by
  cases i <;> cases j
  · -- `(false, false)`: `O1 * v ⊆ O1 ↔ v ∈ O1`
    have hs : sBimod11 false false = 1 := rfl
    rw [hs, one_smul]
    constructor
    · intro hv a ha; exact O1.mul_mem ha hv
    · intro h; simpa [bimod11, R11] using h 1 O1.one_mem
  · -- `(false, true)`: `O1 * v ⊆ I12_11 ↔ v ∈ I12_11`
    have hs : sBimod11 false true = 1 := rfl
    rw [hs, one_smul]
    constructor
    · intro hv a ha; exact R11_mul_left_O1 true ha hv
    · intro h; simpa [bimod11, R11] using h 1 O1.one_mem
  · -- `(true, false)`: `I12_11 * v ⊆ O1 ↔ 2 • v ∈ star I12_11`
    have hs : sBimod11 true false = 2 := rfl
    rw [hs]
    constructor
    · rintro ⟨w, hw, h2v⟩ a ha
      have h2v' : star w = (2 : ℚ) • v := h2v
      have h1 : (2 : ℚ) • (a * v) = a * star w := by
        rw [← Algebra.mul_smul_comm, ← h2v']
      have h2 := I12_11_mul_star_I12_11_div2 ha hw
      have h3 : a * v = (1 / 2 : ℚ) • (a * star w) := by
        rw [← h1, smul_smul]; norm_num
      rwa [h3]
    · intro h
      have h0 := h (basisI12_11 0) ⟨![1, 0, 0, 0], by simp [ofCoord, Fin.sum_univ_four]⟩
      have h1 := h (basisI12_11 1) ⟨![0, 1, 0, 0], by simp [ofCoord, Fin.sum_univ_four]⟩
      have h2 := h (basisI12_11 2) ⟨![0, 0, 1, 0], by simp [ofCoord, Fin.sum_univ_four]⟩
      obtain ⟨w0, hw0⟩ := h0
      obtain ⟨w1, hw1⟩ := h1
      obtain ⟨w2, hw2⟩ := h2
      have h2v_eq : (2 : ℚ) • v = ofCoord basisO1 w0 := by
        have : basisI12_11 0 * v = (2 : ℚ) • v := by ext <;> simp [basisI12_11]
        rw [← this, ← hw0]
      have hv_eq : v = ⟨(w0 0 : ℚ) / 2 + (w0 2 : ℚ) / 4, (w0 1 : ℚ) / 2 + (w0 3 : ℚ) / 4,
          (w0 2 : ℚ) / 4, (w0 3 : ℚ) / 4⟩ := by
        have h' := congrArg ((1 / 2 : ℚ) • ·) h2v_eq
        rw [smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul] at h'
        rw [h', TauTrack.GrossZagier.ofCoord_O1]; ext <;> simp <;> ring
      have hmod1 : (2 : ℤ) ∣ w0 0 - w0 3 := by
        have himJ1 := congrArg QuaternionAlgebra.imJ hw1
        rw [hv_eq, TauTrack.GrossZagier.ofCoord_O1] at himJ1
        simp [basisI12_11] at himJ1
        have hcomb : ((w0 0 - w0 3 : ℤ) : ℚ) = 2 * ((-w1 2 - w0 3 : ℤ) : ℚ) := by
          push_cast; linarith
        exact ⟨-w1 2 - w0 3, by exact_mod_cast hcomb⟩
      have hmod2 : (2 : ℤ) ∣ -(w0 1 + w0 2 + w0 3) := by
        have himJ2 := congrArg QuaternionAlgebra.imJ hw2
        rw [hv_eq, TauTrack.GrossZagier.ofCoord_O1] at himJ2
        simp [basisI12_11] at himJ2
        have hcomb : ((-(w0 1 + w0 2 + w0 3) : ℤ) : ℚ) = 2 * ((w2 2 - w0 2 : ℤ) : ℚ) := by
          push_cast; linarith
        exact ⟨w2 2 - w0 2, by exact_mod_cast hcomb⟩
      obtain ⟨q0, hq0⟩ := hmod1
      obtain ⟨q3, hq3⟩ := hmod2
      refine ⟨(2 : ℚ) • star v, ?_, by
        change star ((2 : ℚ) • star v) = (2 : ℚ) • v
        ext <;> simp⟩
      refine ⟨![q0, w0 2, w0 3, q3], ?_⟩
      rw [ofCoord_I12_11, hv_eq]
      have hq0_q : (w0 0 : ℚ) - w0 3 = 2 * q0 := by exact_mod_cast hq0
      have hq3_q : -((w0 1 : ℚ) + w0 2 + w0 3) = 2 * q3 := by exact_mod_cast hq3
      ext <;> simp <;> linarith
  · -- `(true, true)`: `I12_11 * v ⊆ I12_11 ↔ v ∈ O2`
    have hs : sBimod11 true true = 1 := rfl
    rw [hs, one_smul]
    constructor
    · intro hv a ha; exact I12_11_mul_O2 ha hv
    · intro h; exact (mul_mem_R11_iff true v).mp h

/-- Explicit ring isomorphism `O1 →+* M₂(ZMod 16)` via `I = !![0, -1; 1, 0]`,
`(1+j)/2 = !![4, 1; 1, -3]`, `(i+k)/2 = !![-1, 3; 4, 1]`. -/
private noncomputable def rho1_16_fun (w : Fin 4 → ℤ) : Matrix (Fin 2) (Fin 2) (ZMod 16) :=
  !![((w 0 + 4 * w 2 - w 3 : ℤ) : ZMod 16), ((-w 1 + w 2 + 3 * w 3 : ℤ) : ZMod 16);
     ((w 1 + w 2 + 4 * w 3 : ℤ) : ZMod 16), ((w 0 - 3 * w 2 + w 3 : ℤ) : ZMod 16)]

private lemma bimod11CoordEquiv_O1_symm (w : Fin 4 → ℤ) :
    ((bimod11CoordEquiv false false).symm w).1 = ofCoord basisO1 w := rfl

private noncomputable def rho1_16 : O1 →+* Matrix (Fin 2) (Fin 2) (ZMod 16) where
  toFun x := rho1_16_fun (bimod11CoordEquiv false false ⟨x.1, x.2⟩)
  map_one' := by
    change rho1_16_fun (bimod11CoordEquiv false false ⟨1, O1.one_mem⟩) = 1
    have h1 : bimod11CoordEquiv false false ⟨1, O1.one_mem⟩ = ![1, 0, 0, 0] := by
      apply (bimod11CoordEquiv false false).symm.injective
      rw [AddEquiv.symm_apply_apply]
      apply Subtype.ext
      rw [bimod11CoordEquiv_O1_symm]
      ext <;> simp [TauTrack.GrossZagier.ofCoord_O1]
    rw [h1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [rho1_16_fun]
  map_zero' := by
    change rho1_16_fun (bimod11CoordEquiv false false ⟨0, O1.zero_mem⟩) = 0
    have h0 : bimod11CoordEquiv false false ⟨0, O1.zero_mem⟩ = 0 := map_zero _
    rw [h0]
    ext i j; fin_cases i <;> fin_cases j <;> simp [rho1_16_fun]
  map_add' x y := by
    have hadd : bimod11CoordEquiv false false ⟨(x + y).1, (x + y).2⟩ =
        bimod11CoordEquiv false false ⟨x.1, x.2⟩ + bimod11CoordEquiv false false ⟨y.1, y.2⟩ :=
      map_add (bimod11CoordEquiv false false) ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
    change rho1_16_fun (bimod11CoordEquiv false false ⟨(x + y).1, (x + y).2⟩) = _
    rw [hadd]
    ext i j; fin_cases i <;> fin_cases j <;> simp [rho1_16_fun] <;> ring
  map_mul' x y := by
    set a := bimod11CoordEquiv false false ⟨x.1, x.2⟩
    set b := bimod11CoordEquiv false false ⟨y.1, y.2⟩
    have hx : x.1 = ofCoord basisO1 a := by
      rw [← bimod11CoordEquiv_O1_symm a]
      exact (congrArg Subtype.val ((bimod11CoordEquiv false false).symm_apply_apply ⟨x.1, x.2⟩)).symm
    have hy : y.1 = ofCoord basisO1 b := by
      rw [← bimod11CoordEquiv_O1_symm b]
      exact (congrArg Subtype.val ((bimod11CoordEquiv false false).symm_apply_apply ⟨y.1, y.2⟩)).symm
    let c0 : ℤ := a 0 * b 0 - a 1 * b 1 - 3 * a 2 * b 2 - 3 * a 3 * b 3 - a 3 * b 1
    let c1 : ℤ := a 0 * b 1 + a 1 * b 0 + 3 * a 2 * b 3 - 3 * a 3 * b 2 + a 2 * b 1
    let c2 : ℤ := a 0 * b 2 + a 2 * b 0 + a 2 * b 2 + a 3 * b 1 - a 1 * b 3
    let c3 : ℤ := a 0 * b 3 + a 3 * b 0 + a 1 * b 2 - a 2 * b 1 + a 3 * b 2
    let c : Fin 4 → ℤ := ![c0, c1, c2, c3]
    have hxy : x.1 * y.1 = ofCoord basisO1 c := by
      rw [hx, hy]
      ext <;> simp [TauTrack.GrossZagier.ofCoord_O1, c, c0, c1, c2, c3] <;> ring
    have hc : bimod11CoordEquiv false false ⟨(x * y).1, (x * y).2⟩ = c := by
      apply (bimod11CoordEquiv false false).symm.injective
      rw [AddEquiv.symm_apply_apply]
      exact Subtype.ext hxy
    change rho1_16_fun (bimod11CoordEquiv false false ⟨(x * y).1, (x * y).2⟩) = rho1_16_fun a * rho1_16_fun b
    rw [hc]
    have hc0 : c 0 = c0 := rfl; have hc1 : c 1 = c1 := rfl
    have hc2 : c 2 = c2 := rfl; have hc3 : c 3 = c3 := rfl
    have h16 : (16 : ZMod 16) = 0 := rfl
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [rho1_16_fun, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, hc0, hc1, hc2, hc3, c0, c1, c2, c3]; push_cast)
    · linear_combination -((a 2 : ZMod 16) * b 2 + a 3 * b 3) * h16
    · linear_combination -((a 2 : ZMod 16) * b 3 - a 3 * b 2) * h16
    · linear_combination ((a 2 : ZMod 16) * b 3 - a 3 * b 2) * h16
    · linear_combination -((a 2 : ZMod 16) * b 2 + a 3 * b 3) * h16

private lemma det_rho1_16 (x : O1) :
    (rho1_16 x).det = ((bimod11CoordEquiv false false ⟨x.1, x.2⟩ 0 ^ 2 +
      bimod11CoordEquiv false false ⟨x.1, x.2⟩ 0 * bimod11CoordEquiv false false ⟨x.1, x.2⟩ 2 +
      bimod11CoordEquiv false false ⟨x.1, x.2⟩ 1 ^ 2 +
      bimod11CoordEquiv false false ⟨x.1, x.2⟩ 1 * bimod11CoordEquiv false false ⟨x.1, x.2⟩ 3 +
      3 * bimod11CoordEquiv false false ⟨x.1, x.2⟩ 2 ^ 2 +
      3 * bimod11CoordEquiv false false ⟨x.1, x.2⟩ 3 ^ 2 : ℤ) : ZMod 16) := by
  set w := bimod11CoordEquiv false false ⟨x.1, x.2⟩
  change (rho1_16_fun w).det = _
  simp only [rho1_16_fun, Matrix.det_fin_two_of]
  push_cast
  have h16 : (16 : ZMod 16) = 0 := rfl
  linear_combination -((w 2 : ZMod 16) ^ 2 + (w 3 : ZMod 16) ^ 2) * h16

private lemma det_rho1_16_eq_nrd (x : O1) {k : ℕ} (hk : nrd x.1 = (k : ℚ)) :
    (rho1_16 x).det = (k : ZMod 16) := by
  set w := bimod11CoordEquiv false false ⟨x.1, x.2⟩
  have hx : x.1 = ofCoord basisO1 w := by
    rw [← bimod11CoordEquiv_O1_symm w]
    exact (congrArg Subtype.val ((bimod11CoordEquiv false false).symm_apply_apply ⟨x.1, x.2⟩)).symm
  have hn : (w 0 ^ 2 + w 0 * w 2 + w 1 ^ 2 + w 1 * w 3 + 3 * w 2 ^ 2 + 3 * w 3 ^ 2 : ℤ) = (k : ℤ) := by
    rw [hx, nrd, TauTrack.GrossZagier.ofCoord_O1] at hk
    exact_mod_cast (by push_cast; linarith :
      ((w 0 ^ 2 + w 0 * w 2 + w 1 ^ 2 + w 1 * w 3 + 3 * w 2 ^ 2 + 3 * w 3 ^ 2 : ℤ) : ℚ) = ((k : ℤ) : ℚ))
  rw [det_rho1_16, hn, Int.cast_natCast]

/-- Explicit inverse of `rho1_16_fun` on coordinates mod 16: `53 * 13 ≡ 1 (mod 16)`! -/
private lemma rho1_16_dvd_iff (x : O1) (d : ℕ) (hd : d ∣ 16) :
    (∃ z ∈ O1, x.1 = (d : ℤ) • z) ↔ ∀ r c : Fin 2, ((d : ℤ) : ZMod 16) ∣ rho1_16 x r c := by
  set w := bimod11CoordEquiv false false ⟨x.1, x.2⟩
  have hiff_w : (∃ z ∈ O1, x.1 = (d : ℤ) • z) ↔ ∀ i : Fin 4, (d : ℤ) ∣ w i :=
    exists_zsmul_bimod11_iff false false ⟨x.1, x.2⟩ (d : ℤ)
  rw [hiff_w]
  have hd_mod : ∀ a : ℤ, (d : ℤ) ∣ a ↔ ((d : ℤ) : ZMod 16) ∣ (a : ZMod 16) := by
    intro a
    constructor
    · rintro ⟨q, rfl⟩; exact ⟨(q : ZMod 16), by push_cast; rfl⟩
    · rintro ⟨q, hq⟩
      have h16 : (16 : ℤ) ∣ a - (d : ℤ) * q.val := by
        rw [show (16 : ℤ) = ((16 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; simp [hq]
      obtain ⟨s, hs⟩ := h16
      obtain ⟨t, ht⟩ := hd
      refine ⟨q.val + t * s, ?_⟩
      have ht' : (16 : ℤ) = (d : ℤ) * (t : ℤ) := by exact_mod_cast ht
      calc a = (a - (d : ℤ) * q.val) + (d : ℤ) * q.val := by ring
        _ = 16 * s + (d : ℤ) * q.val := by rw [hs]
        _ = (d : ℤ) * (q.val + t * s) := by rw [ht']; ring
  simp_rw [hd_mod]
  constructor
  · intro h r c
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    fin_cases r <;> fin_cases c <;>
      (change ((d : ℤ) : ZMod 16) ∣ rho1_16_fun w _ _; simp only [rho1_16_fun, Matrix.of_apply]; push_cast)
    · exact dvd_sub (dvd_add h0 (dvd_mul_of_dvd_right h2 _)) h3
    · exact dvd_add (dvd_add (dvd_neg.mpr h1) h2) (dvd_mul_of_dvd_right h3 _)
    · exact dvd_add (dvd_add h1 h2) (dvd_mul_of_dvd_right h3 _)
    · exact dvd_add (dvd_sub h0 (dvd_mul_of_dvd_right h2 _)) h3
  · intro h
    have h00 := h 0 0; have h01 := h 0 1; have h10 := h 1 0; have h11 := h 1 1
    change ((d : ℤ) : ZMod 16) ∣ ((w 0 + 4 * w 2 - w 3 : ℤ) : ZMod 16) at h00
    change ((d : ℤ) : ZMod 16) ∣ ((-w 1 + w 2 + 3 * w 3 : ℤ) : ZMod 16) at h01
    change ((d : ℤ) : ZMod 16) ∣ ((w 1 + w 2 + 4 * w 3 : ℤ) : ZMod 16) at h10
    change ((d : ℤ) : ZMod 16) ∣ ((w 0 - 3 * w 2 + w 3 : ℤ) : ZMod 16) at h11
    push_cast at h00 h01 h10 h11
    have hA : ((d : ℤ) : ZMod 16) ∣ 7 * (w 2 : ZMod 16) - 2 * (w 3 : ZMod 16) := by
      have : 7 * (w 2 : ZMod 16) - 2 * (w 3 : ZMod 16) =
          ((w 0 : ZMod 16) + 4 * w 2 - w 3) - ((w 0 : ZMod 16) - 3 * w 2 + w 3) := by ring
      rw [this]; exact dvd_sub h00 h11
    have hB : ((d : ℤ) : ZMod 16) ∣ 2 * (w 2 : ZMod 16) + 7 * (w 3 : ZMod 16) := by
      have : 2 * (w 2 : ZMod 16) + 7 * (w 3 : ZMod 16) =
          (-(w 1 : ZMod 16) + w 2 + 3 * w 3) + ((w 1 : ZMod 16) + w 2 + 4 * w 3) := by ring
      rw [this]; exact dvd_add h01 h10
    have hw2 : ((d : ℤ) : ZMod 16) ∣ (w 2 : ZMod 16) := by
      have : (w 2 : ZMod 16) = 13 * (7 * (7 * (w 2 : ZMod 16) - 2 * (w 3 : ZMod 16)) +
          2 * (2 * (w 2 : ZMod 16) + 7 * (w 3 : ZMod 16))) := by
        have h1 : (13 : ZMod 16) * 53 = 1 := rfl
        linear_combination -(w 2 : ZMod 16) * h1
      rw [this]
      exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hA _) (dvd_mul_of_dvd_right hB _)) _
    have hw3 : ((d : ℤ) : ZMod 16) ∣ (w 3 : ZMod 16) := by
      have : (w 3 : ZMod 16) = 13 * (7 * (2 * (w 2 : ZMod 16) + 7 * (w 3 : ZMod 16)) -
          2 * (7 * (w 2 : ZMod 16) - 2 * (w 3 : ZMod 16))) := by
        have h1 : (13 : ZMod 16) * 53 = 1 := rfl
        linear_combination -(w 3 : ZMod 16) * h1
      rw [this]
      exact dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right hB _) (dvd_mul_of_dvd_right hA _)) _
    have hw0 : ((d : ℤ) : ZMod 16) ∣ (w 0 : ZMod 16) := by
      have : (w 0 : ZMod 16) = ((w 0 : ZMod 16) + 4 * w 2 - w 3) - 4 * w 2 + w 3 := by ring
      rw [this]; exact dvd_add (dvd_sub h00 (dvd_mul_of_dvd_right hw2 _)) hw3
    have hw1 : ((d : ℤ) : ZMod 16) ∣ (w 1 : ZMod 16) := by
      have : (w 1 : ZMod 16) = ((w 1 : ZMod 16) + w 2 + 4 * w 3) - w 2 - 4 * w 3 := by ring
      rw [this]; exact dvd_sub (dvd_sub h10 hw2) (dvd_mul_of_dvd_right hw3 _)
    intro i; fin_cases i
    · exact hw0
    · exact hw1
    · exact hw2
    · exact hw3

/-- Explicit element `g₁₂ ∈ I12_11` of reduced norm `10 = 2 * 5` (coprime to 2!). -/
private def g12_11 : B11 := basisI12_11 1 + basisI12_11 2

private lemma g12_11_mem_I12 : g12_11 ∈ I12_11 :=
  ⟨![0, 1, 1, 0], by rw [ofCoord_I12_11]; ext <;> simp [g12_11, basisI12_11] <;> norm_num⟩

private lemma nrd_g12_11 : nrd g12_11 = 10 := by
  simp [g12_11, basisI12_11, nrd]; norm_num

private lemma g12_11_mul_star : g12_11 * star g12_11 = ⟨10, 0, 0, 0⟩ := by
  ext <;> simp [g12_11, basisI12_11] <;> norm_num

private lemma star_mul_g12_11 : star g12_11 * g12_11 = ⟨10, 0, 0, 0⟩ := by
  ext <;> simp [g12_11, basisI12_11] <;> norm_num

/-- Unified mod-16 matrix map `mu11_16 i j : bimod11 i j →+ M₂(ZMod 16)` via `g12_11`. -/
private noncomputable def mu11_16 (i j : Bool) (x : B11) (hx : x ∈ bimod11 i j) :
    Matrix (Fin 2) (Fin 2) (ZMod 16) :=
  match i, j with
  | false, false => rho1_16 ⟨x, hx⟩
  | false, true  => rho1_16 ⟨(1 / 2 : ℚ) • (x * star g12_11),
      I12_11_mul_star_I12_11_div2 hx g12_11_mem_I12⟩
  | true, false  => (13 : ZMod 16) • rho1_16 ⟨(1 / 2 : ℚ) • (g12_11 * x), by
      obtain ⟨w, hw, rfl⟩ := hx
      exact I12_11_mul_star_I12_11_div2 g12_11_mem_I12 hw⟩
  | true, true   => (13 : ZMod 16) • rho1_16 ⟨(1 / 2 : ℚ) • (g12_11 * x * star g12_11),
      I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 hx) g12_11_mem_I12⟩

private lemma rho1_16_congr {a b : O1} (h : a.1 = b.1) : rho1_16 a = rho1_16 b :=
  congrArg rho1_16 (Subtype.ext h)

private lemma rho1_16_zsmul (n : ℤ) (u : O1) :
    rho1_16 ⟨n • u.1, O1.zsmul_mem u.2 n⟩ = (n : ZMod 16) • rho1_16 u := by
  change rho1_16_fun (bimod11CoordEquiv false false (n • (⟨u.1, u.2⟩ : bimod11 false false))) =
    (n : ZMod 16) • rho1_16_fun (bimod11CoordEquiv false false ⟨u.1, u.2⟩)
  rw [map_zsmul]
  ext r c; fin_cases r <;> fin_cases c <;> simp [rho1_16_fun] <;> ring

private lemma mu11_16_one (i : Bool) :
    mu11_16 i i 1 (by cases i <;> [exact O1.one_mem; exact O2.one_mem]) = 1 := by
  cases i
  · exact map_one rho1_16
  · simp only [mu11_16]
    have h1 : rho1_16 ⟨(1 / 2 : ℚ) • (g12_11 * 1 * star g12_11),
        I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 O2.one_mem) g12_11_mem_I12⟩ =
        rho1_16 ⟨(5 : ℤ) • (1 : B11), O1.zsmul_mem O1.one_mem 5⟩ := by
      refine rho1_16_congr ?_
      change (1 / 2 : ℚ) • (g12_11 * 1 * star g12_11) = (5 : ℤ) • (1 : B11)
      rw [mul_one, g12_11_mul_star, ← Int.cast_smul_eq_zsmul ℚ]; ext <;> simp; norm_num
    rw [h1, rho1_16_zsmul 5 ⟨1, O1.one_mem⟩]
    change (13 : ZMod 16) • ((5 : ZMod 16) • rho1_16 1) = 1
    rw [map_one, smul_smul, show (13 : ZMod 16) * 5 = 1 from rfl, one_smul]

private lemma mu11_16_add (i j : Bool) {x y : B11} (hx : x ∈ bimod11 i j) (hy : y ∈ bimod11 i j) :
    mu11_16 i j (x + y) ((bimod11 i j).add_mem hx hy) = mu11_16 i j x hx + mu11_16 i j y hy := by
  cases i <;> cases j
  · change rho1_16 ⟨x + y, _⟩ = rho1_16 ⟨x, hx⟩ + rho1_16 ⟨y, hy⟩
    rw [← map_add]; exact rho1_16_congr rfl
  · simp only [mu11_16, ← map_add]
    exact rho1_16_congr (by simp [add_mul, smul_add])
  · simp only [mu11_16, ← smul_add, ← map_add]
    congr 1; exact rho1_16_congr (by simp [mul_add, smul_add])
  · simp only [mu11_16, ← smul_add, ← map_add]
    congr 1; exact rho1_16_congr (by simp [mul_add, add_mul, smul_add])

private lemma mu11_16_zsmul (i j : Bool) (n : ℤ) {x : B11} (hx : x ∈ bimod11 i j) :
    mu11_16 i j (n • x) ((bimod11 i j).zsmul_mem hx n) = (n : ZMod 16) • mu11_16 i j x hx := by
  have hz_smul : ∀ (a : B11), n • a = (n : ℚ) • a := fun a ↦ (Int.cast_smul_eq_zsmul ℚ n a).symm
  cases i <;> cases j
  · exact rho1_16_zsmul n ⟨x, hx⟩
  · simp only [mu11_16]
    rw [← rho1_16_zsmul n ⟨(1 / 2 : ℚ) • (x * star g12_11), I12_11_mul_star_I12_11_div2 hx g12_11_mem_I12⟩]
    refine rho1_16_congr ?_
    change (1 / 2 : ℚ) • ((n • x) * star g12_11) = n • ((1 / 2 : ℚ) • (x * star g12_11))
    rw [hz_smul, hz_smul, Algebra.smul_mul_assoc, smul_comm]
  · simp only [mu11_16]
    have hx' : (1 / 2 : ℚ) • (g12_11 * x) ∈ O1 := by
      obtain ⟨w, hw, rfl⟩ := hx; exact I12_11_mul_star_I12_11_div2 g12_11_mem_I12 hw
    rw [smul_comm, ← rho1_16_zsmul n ⟨(1 / 2 : ℚ) • (g12_11 * x), hx'⟩]
    congr 1; refine rho1_16_congr ?_
    change (1 / 2 : ℚ) • (g12_11 * (n • x)) = n • ((1 / 2 : ℚ) • (g12_11 * x))
    rw [hz_smul, hz_smul, Algebra.mul_smul_comm, smul_comm]
  · simp only [mu11_16]
    rw [smul_comm, ← rho1_16_zsmul n ⟨(1 / 2 : ℚ) • (g12_11 * x * star g12_11),
      I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 hx) g12_11_mem_I12⟩]
    congr 1; refine rho1_16_congr ?_
    change (1 / 2 : ℚ) • (g12_11 * (n • x) * star g12_11) = n • ((1 / 2 : ℚ) • (g12_11 * x * star g12_11))
    rw [hz_smul, hz_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_comm]

private lemma mu11_16_mul_left (i j : Bool) {a b : B11} (ha : a ∈ O11 i) (hb : b ∈ bimod11 i j) :
    mu11_16 i j (a * b) (O11_mul_bimod11 i j ha hb) =
      mu11_16 i i a (by cases i <;> exact ha) * mu11_16 i j b hb := by
  have hten : ∀ x y : B11, x * (star g12_11 * g12_11) * y = (10 : ℚ) • (x * y) := fun x y ↦ by
    rw [star_mul_g12_11]; ext <;> simp <;> ring
  have h5z : ∀ x : B11, (5 : ℤ) • ((1 / 2 : ℚ) • x) = (5 / 2 : ℚ) • x := fun x ↦ by
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul]; norm_num
  cases i <;> cases j
  · change rho1_16 ⟨a * b, _⟩ = rho1_16 ⟨a, ha⟩ * rho1_16 ⟨b, hb⟩
    rw [← map_mul]; exact rho1_16_congr rfl
  · simp only [mu11_16, ← map_mul]
    exact rho1_16_congr (by simp [Algebra.mul_smul_comm, mul_assoc])
  · simp only [mu11_16]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul]
    have hb' : (1 / 2 : ℚ) • (g12_11 * (a * b)) ∈ O1 := by
      obtain ⟨w, hw, h⟩ := O11_mul_bimod11 true false ha hb
      rw [← h]; exact I12_11_mul_star_I12_11_div2 g12_11_mem_I12 hw
    have hprod : rho1_16 (⟨(1 / 2 : ℚ) • (g12_11 * a * star g12_11),
        I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 ha) g12_11_mem_I12⟩ *
        ⟨(1 / 2 : ℚ) • (g12_11 * b), by obtain ⟨w, hw, rfl⟩ := hb; exact I12_11_mul_star_I12_11_div2 g12_11_mem_I12 hw⟩) =
        rho1_16 ⟨(5 : ℤ) • ((1 / 2 : ℚ) • (g12_11 * (a * b))), O1.zsmul_mem hb' 5⟩ := by
      refine rho1_16_congr ?_
      change ((1 / 2 : ℚ) • (g12_11 * a * star g12_11)) * ((1 / 2 : ℚ) • (g12_11 * b)) =
        (5 : ℤ) • ((1 / 2 : ℚ) • (g12_11 * (a * b)))
      rw [h5z, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        show (g12_11 * a * star g12_11) * (g12_11 * b) = (g12_11 * a) * (star g12_11 * g12_11) * b by
          simp only [mul_assoc], hten, smul_smul]
      congr 1; norm_num; simp only [mul_assoc]
    rw [hprod, rho1_16_zsmul 5 ⟨(1 / 2 : ℚ) • (g12_11 * (a * b)), hb'⟩, smul_smul,
      show (13 : ZMod 16) * 13 * ((5 : ℤ) : ZMod 16) = 13 from rfl]
  · simp only [mu11_16]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul]
    have hab' : (1 / 2 : ℚ) • (g12_11 * (a * b) * star g12_11) ∈ O1 :=
      I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 (O2.mul_mem ha hb)) g12_11_mem_I12
    have hprod : rho1_16 (⟨(1 / 2 : ℚ) • (g12_11 * a * star g12_11),
        I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 ha) g12_11_mem_I12⟩ *
        ⟨(1 / 2 : ℚ) • (g12_11 * b * star g12_11),
          I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 hb) g12_11_mem_I12⟩) =
        rho1_16 ⟨(5 : ℤ) • ((1 / 2 : ℚ) • (g12_11 * (a * b) * star g12_11)), O1.zsmul_mem hab' 5⟩ := by
      refine rho1_16_congr ?_
      change ((1 / 2 : ℚ) • (g12_11 * a * star g12_11)) * ((1 / 2 : ℚ) • (g12_11 * b * star g12_11)) =
        (5 : ℤ) • ((1 / 2 : ℚ) • (g12_11 * (a * b) * star g12_11))
      rw [h5z, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        show (g12_11 * a * star g12_11) * (g12_11 * b * star g12_11) =
          (g12_11 * a) * (star g12_11 * g12_11) * (b * star g12_11) by simp only [mul_assoc],
        hten, smul_smul]
      congr 1; norm_num; simp only [mul_assoc]
    rw [hprod, rho1_16_zsmul 5 ⟨(1 / 2 : ℚ) • (g12_11 * (a * b) * star g12_11), hab'⟩, smul_smul,
      show (13 : ZMod 16) * 13 * ((5 : ℤ) : ZMod 16) = 13 from rfl]

private lemma mu11_16_mul_right (i j : Bool) {b c : B11} (hb : b ∈ bimod11 i j) (hc : c ∈ O11 j) :
    mu11_16 i j (b * c) (bimod11_mul_O11 i j hb hc) =
      mu11_16 i j b hb * mu11_16 j j c (by cases j <;> exact hc) := by
  have hten : ∀ x y : B11, x * (star g12_11 * g12_11) * y = (10 : ℚ) • (x * y) := fun x y ↦ by
    rw [star_mul_g12_11]; ext <;> simp <;> ring
  have h5z : ∀ x : B11, (5 : ℤ) • ((1 / 2 : ℚ) • x) = (5 / 2 : ℚ) • x := fun x ↦ by
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul]; norm_num
  cases i <;> cases j
  · change rho1_16 ⟨b * c, _⟩ = rho1_16 ⟨b, hb⟩ * rho1_16 ⟨c, hc⟩
    rw [← map_mul]; exact rho1_16_congr rfl
  · simp only [mu11_16]
    rw [Matrix.mul_smul, ← map_mul]
    have hbc' : (1 / 2 : ℚ) • (b * c * star g12_11) ∈ O1 :=
      I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 hb hc) g12_11_mem_I12
    have hprod : rho1_16 (⟨(1 / 2 : ℚ) • (b * star g12_11),
        I12_11_mul_star_I12_11_div2 hb g12_11_mem_I12⟩ *
        ⟨(1 / 2 : ℚ) • (g12_11 * c * star g12_11),
          I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 hc) g12_11_mem_I12⟩) =
        rho1_16 ⟨(5 : ℤ) • ((1 / 2 : ℚ) • (b * c * star g12_11)), O1.zsmul_mem hbc' 5⟩ := by
      refine rho1_16_congr ?_
      change ((1 / 2 : ℚ) • (b * star g12_11)) * ((1 / 2 : ℚ) • (g12_11 * c * star g12_11)) =
        (5 : ℤ) • ((1 / 2 : ℚ) • (b * c * star g12_11))
      rw [h5z, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        show (b * star g12_11) * (g12_11 * c * star g12_11) =
          b * (star g12_11 * g12_11) * (c * star g12_11) by simp only [mul_assoc],
        hten, smul_smul]
      congr 1; norm_num; simp only [mul_assoc]
    rw [hprod, rho1_16_zsmul 5 ⟨(1 / 2 : ℚ) • (b * c * star g12_11), hbc'⟩, smul_smul,
      show (13 : ZMod 16) * ((5 : ℤ) : ZMod 16) = 1 from rfl, one_smul]
  · simp only [mu11_16]
    rw [Matrix.smul_mul, ← map_mul]
    congr 1; exact rho1_16_congr (by simp [Algebra.smul_mul_assoc, mul_assoc])
  · simp only [mu11_16]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul]
    have hbc' : (1 / 2 : ℚ) • (g12_11 * (b * c) * star g12_11) ∈ O1 :=
      I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 (O2.mul_mem hb hc)) g12_11_mem_I12
    have hprod : rho1_16 (⟨(1 / 2 : ℚ) • (g12_11 * b * star g12_11),
        I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 hb) g12_11_mem_I12⟩ *
        ⟨(1 / 2 : ℚ) • (g12_11 * c * star g12_11),
          I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 hc) g12_11_mem_I12⟩) =
        rho1_16 ⟨(5 : ℤ) • ((1 / 2 : ℚ) • (g12_11 * (b * c) * star g12_11)), O1.zsmul_mem hbc' 5⟩ := by
      refine rho1_16_congr ?_
      change ((1 / 2 : ℚ) • (g12_11 * b * star g12_11)) * ((1 / 2 : ℚ) • (g12_11 * c * star g12_11)) =
        (5 : ℤ) • ((1 / 2 : ℚ) • (g12_11 * (b * c) * star g12_11))
      rw [h5z, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        show (g12_11 * b * star g12_11) * (g12_11 * c * star g12_11) =
          (g12_11 * b) * (star g12_11 * g12_11) * (c * star g12_11) by simp only [mul_assoc],
        hten, smul_smul]
      congr 1; norm_num; simp only [mul_assoc]
    rw [hprod, rho1_16_zsmul 5 ⟨(1 / 2 : ℚ) • (g12_11 * (b * c) * star g12_11), hbc'⟩, smul_smul,
      show (13 : ZMod 16) * 13 * ((5 : ℤ) : ZMod 16) = 13 from rfl]

private def uScale11_16 : Bool → Bool → ZMod 16
  | false, false => 1
  | false, true  => 5
  | true,  false => 13
  | true,  true  => 1

private lemma isUnit_uScale11_16 (i j : Bool) : IsUnit (uScale11_16 i j) := by
  cases i <;> cases j
  · exact isUnit_one
  · exact ⟨⟨5, 13, rfl, rfl⟩, rfl⟩
  · exact ⟨⟨13, 5, rfl, rfl⟩, rfl⟩
  · exact isUnit_one

private lemma det_mu11_16 (i j : Bool) {x : B11} (hx : x ∈ bimod11 i j) {k : ℕ}
    (hk : nrd x = nrdScale11 i j * (k : ℚ)) :
    (mu11_16 i j x hx).det = uScale11_16 i j * (k : ZMod 16) := by
  have hn_smul : ∀ (c : ℚ) (y : B11), nrd (c • y) = c ^ 2 * nrd y := fun c y ↦ by
    simp [nrd]; ring
  cases i <;> cases j
  · simp only [nrdScale11, ite_true, one_mul] at hk
    simp only [mu11_16, uScale11_16, one_mul]
    exact det_rho1_16_eq_nrd ⟨x, hx⟩ hk
  · simp only [nrdScale11, Bool.false_eq_true, ite_false] at hk
    simp only [mu11_16, uScale11_16]
    have h1 : nrd ((1 / 2 : ℚ) • (x * star g12_11)) = ((5 * k : ℕ) : ℚ) := by
      rw [hn_smul, nrd_mul_B11, nrd_star_B11, hk, nrd_g12_11]; push_cast; ring
    have hdet := det_rho1_16_eq_nrd ⟨(1 / 2 : ℚ) • (x * star g12_11),
      I12_11_mul_star_I12_11_div2 hx g12_11_mem_I12⟩ h1
    simpa [Nat.cast_mul] using hdet
  · simp only [nrdScale11, Bool.true_eq_false, ite_false] at hk
    simp only [mu11_16, uScale11_16, Matrix.det_smul, Fintype.card_fin]
    have h1 : nrd ((1 / 2 : ℚ) • (g12_11 * x)) = ((5 * k : ℕ) : ℚ) := by
      rw [hn_smul, nrd_mul_B11, hk, nrd_g12_11]; push_cast; ring
    have hdet := det_rho1_16_eq_nrd ⟨(1 / 2 : ℚ) • (g12_11 * x), by
      obtain ⟨w, hw, rfl⟩ := hx; exact I12_11_mul_star_I12_11_div2 g12_11_mem_I12 hw⟩ h1
    rw [hdet, Nat.cast_mul]
    have h13 : (13 : ZMod 16) ^ 2 * 5 = 13 := rfl
    linear_combination (k : ZMod 16) * h13
  · simp only [nrdScale11, ite_true, one_mul] at hk
    simp only [mu11_16, uScale11_16, one_mul, Matrix.det_smul, Fintype.card_fin]
    have h1 : nrd ((1 / 2 : ℚ) • (g12_11 * x * star g12_11)) = ((25 * k : ℕ) : ℚ) := by
      rw [hn_smul, nrd_mul_B11, nrd_mul_B11, nrd_star_B11, hk, nrd_g12_11]; push_cast; ring
    have hdet := det_rho1_16_eq_nrd ⟨(1 / 2 : ℚ) • (g12_11 * x * star g12_11),
      I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 hx) g12_11_mem_I12⟩ h1
    rw [hdet, Nat.cast_mul]
    have h25 : (13 : ZMod 16) ^ 2 * 25 = 1 := rfl
    linear_combination (k : ZMod 16) * h25

private lemma mu11_16_dvd_iff (i j : Bool) {x : B11} (hx : x ∈ bimod11 i j) (d : ℕ) (hd : d ∣ 16) :
    (∃ z ∈ bimod11 i j, x = (d : ℤ) • z) ↔
      ∀ r c : Fin 2, ((d : ℤ) : ZMod 16) ∣ mu11_16 i j x hx r c := by
  have h13_unit : IsUnit (13 : ZMod 16) := ⟨⟨13, 5, rfl, rfl⟩, rfl⟩
  have hsmul13 : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 16),
      (∀ r c, ((d : ℤ) : ZMod 16) ∣ ((13 : ZMod 16) • M) r c) ↔
        ∀ r c, ((d : ℤ) : ZMod 16) ∣ M r c := fun M ↦ by
    constructor
    · intro h r c
      have h1 := dvd_mul_of_dvd_right (h r c) (5 : ZMod 16)
      have h2 : (5 : ZMod 16) * ((13 : ZMod 16) • M) r c = M r c := by
        simp [Matrix.smul_apply, ← mul_assoc, show (5 : ZMod 16) * 13 = 1 from rfl]
      rwa [h2] at h1
    · intro h r c; exact dvd_mul_of_dvd_right (h r c) 13
  have hcop5 : IsCoprime (5 : ℤ) (d : ℤ) := by
    obtain ⟨t, ht⟩ := hd
    have ht' : (d : ℤ) * (t : ℤ) = 16 := by exact_mod_cast ht.symm
    exact ⟨-3, (t : ℤ), by linarith⟩
  have hbez_bimod : ∀ {y : B11}, y ∈ bimod11 i j →
      (∃ z ∈ bimod11 i j, (5 : ℤ) • y = (d : ℤ) • z) →
      ∃ z ∈ bimod11 i j, y = (d : ℤ) • z := by
    intro y hy ⟨z, hz, h5⟩
    obtain ⟨u, v, huv⟩ := hcop5
    refine ⟨u • z + v • y, (bimod11 i j).add_mem ((bimod11 i j).zsmul_mem hz u)
      ((bimod11 i j).zsmul_mem hy v), ?_⟩
    calc y = (1 : ℤ) • y := (one_zsmul y).symm
      _ = (u * 5 + v * d) • y := by rw [huv]
      _ = u • ((5 : ℤ) • y) + v • ((d : ℤ) • y) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = u • ((d : ℤ) • z) + v • ((d : ℤ) • y) := by rw [h5]
      _ = (d : ℤ) • (u • z + v • y) := by rw [smul_add, smul_comm u (d : ℤ), smul_comm v (d : ℤ)]
  cases i <;> cases j
  · exact rho1_16_dvd_iff ⟨x, hx⟩ d hd
  · simp only [mu11_16]
    rw [← rho1_16_dvd_iff _ d hd]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(1 / 2 : ℚ) • (z * star g12_11), I12_11_mul_star_I12_11_div2 hz g12_11_mem_I12, ?_⟩
      change (1 / 2 : ℚ) • (((d : ℤ) • z) * star g12_11) = (d : ℤ) • ((1 / 2 : ℚ) • (z * star g12_11))
      rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, Algebra.smul_mul_assoc, smul_comm]
    · rintro ⟨w, hw, hw_eq⟩
      apply hbez_bimod hx
      refine ⟨w * g12_11, R11_mul_left_O1 true hw g12_11_mem_I12, ?_⟩
      have h1 := congrArg (· * g12_11) hw_eq
      rw [Algebra.smul_mul_assoc, mul_assoc, star_mul_g12_11] at h1
      have h2 : (1 / 2 : ℚ) • (x * (⟨10, 0, 0, 0⟩ : B11)) = (5 : ℤ) • x := by
        rw [← Int.cast_smul_eq_zsmul ℚ]; ext <;> simp <;> ring
      rw [h2] at h1
      calc (5 : ℤ) • x = ((d : ℤ) • w) * g12_11 := h1
        _ = (d : ℤ) • (w * g12_11) := by
          rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, Algebra.smul_mul_assoc]
  · simp only [mu11_16, hsmul13, ← rho1_16_dvd_iff _ d hd]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hz
      refine ⟨(1 / 2 : ℚ) • (g12_11 * star w), I12_11_mul_star_I12_11_div2 g12_11_mem_I12 hw, ?_⟩
      change (1 / 2 : ℚ) • (g12_11 * ((d : ℤ) • star w)) = (d : ℤ) • ((1 / 2 : ℚ) • (g12_11 * star w))
      rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, Algebra.mul_smul_comm, smul_comm]
    · rintro ⟨w, hw, hw_eq⟩
      apply hbez_bimod hx
      refine ⟨star g12_11 * w, ⟨star w * g12_11, R11_mul_left_O1 true (star_mem_O11 false hw) g12_11_mem_I12, by simp⟩, ?_⟩
      have h1 := congrArg (star g12_11 * ·) hw_eq
      rw [Algebra.mul_smul_comm, ← mul_assoc, star_mul_g12_11] at h1
      have h2 : (1 / 2 : ℚ) • ((⟨10, 0, 0, 0⟩ : B11) * x) = (5 : ℤ) • x := by
        rw [← Int.cast_smul_eq_zsmul ℚ]; ext <;> simp <;> ring
      rw [h2] at h1
      calc (5 : ℤ) • x = star g12_11 * ((d : ℤ) • w) := h1
        _ = (d : ℤ) • (star g12_11 * w) := by
          rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, Algebra.mul_smul_comm]
  · simp only [mu11_16, hsmul13, ← rho1_16_dvd_iff _ d hd]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(1 / 2 : ℚ) • (g12_11 * z * star g12_11),
        I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 hz) g12_11_mem_I12, ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, smul_comm]
    · rintro ⟨w, hw, hw_eq⟩
      apply hbez_bimod hx
      apply hbez_bimod ((bimod11 true true).zsmul_mem hx 5)
      have hw' : (1 / 2 : ℚ) • (star g12_11 * w * g12_11) ∈ O2 := by
        change (1 / 2 : ℚ) • (star g12_11 * w * g12_11) ∈ O11 true
        rw [← mul_mem_R11_iff true]
        intro a ha
        have h1 : a * ((1 / 2 : ℚ) • (star g12_11 * w * g12_11)) =
            ((1 / 2 : ℚ) • (a * star g12_11)) * w * g12_11 := by
          simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
        rw [h1]
        exact R11_mul_left_O1 true (O1.mul_mem (I12_11_mul_star_I12_11_div2 ha g12_11_mem_I12) hw) g12_11_mem_I12
      refine ⟨(1 / 2 : ℚ) • (star g12_11 * w * g12_11), hw', ?_⟩
      have h1 := congrArg (fun u ↦ (1 / 2 : ℚ) • (star g12_11 * u * g12_11)) hw_eq
      have h2 : (1 / 2 : ℚ) • (star g12_11 * ((1 / 2 : ℚ) • (g12_11 * x * star g12_11)) * g12_11) =
          (5 : ℤ) • ((5 : ℤ) • x) := by
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
          show star g12_11 * (g12_11 * x * star g12_11) * g12_11 =
            (star g12_11 * g12_11) * x * (star g12_11 * g12_11) by simp only [mul_assoc],
          star_mul_g12_11, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ]
        ext <;> simp <;> ring
      rw [h2] at h1
      calc (5 : ℤ) • ((5 : ℤ) • x) = (1 / 2 : ℚ) • (star g12_11 * ((d : ℤ) • w) * g12_11) := h1
        _ = (d : ℤ) • ((1 / 2 : ℚ) • (star g12_11 * w * g12_11)) := by
          rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, Algebra.mul_smul_comm,
            Algebra.smul_mul_assoc, smul_comm]

/-- Normal form in `M₂(ZMod 16)` for any trace-0 matrix `Ω` with `Ω² = d₀ • 1` (`d₀ ≡ 2 or 3 mod 4`):
there exists `P ∈ GL₂(ZMod 16)` such that `P * Ω * P⁻¹ = !![0, 1; d₀, 0]`. -/
private lemma exists_conj_omega0_16 {d₀ : ℤ} (hd₀ : d₀ % 4 = 2 ∨ d₀ % 4 = 3)
    (Ω : Matrix (Fin 2) (Fin 2) (ZMod 16))
    (htr : Ω 0 0 + Ω 1 1 = 0) (hsq : Ω * Ω = (d₀ : ZMod 16) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 16))) :
    ∃ P : (Matrix (Fin 2) (Fin 2) (ZMod 16))ˣ,
      P.1 * Ω * P.inv = !![0, 1; (d₀ : ZMod 16), 0] := by
  set a := Ω 0 0
  set b := Ω 0 1
  set c := Ω 1 0
  have h11 : Ω 1 1 = -a := eq_neg_of_add_eq_zero_right htr
  have hdet : a * a + b * c = (d₀ : ZMod 16) := by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 16) ↦ M 0 0) hsq
    simpa [Matrix.mul_apply, Fin.sum_univ_two, a, b, c] using h00
  have hunit_or : IsUnit b ∨ IsUnit c := by
    by_contra h
    push Not at h
    have hb_ev : (2 : ZMod 16) ∣ b := by
      have hmod0 : b.val % 2 = 0 := by
        by_contra hodd
        have hcop : Nat.Coprime b.val 16 := by
          have : b.val % 2 = 1 := by omega
          exact (Nat.coprime_pow_right_iff (by norm_num : 0 < 4) b.val 2).mpr
            ((Nat.prime_two.coprime_iff_not_dvd.mpr (fun h2 ↦ by rw [Nat.dvd_iff_mod_eq_zero] at h2; omega)).symm)
        exact h.1 ((ZMod.isUnit_iff_coprime b.val 16).mpr hcop |> fun hu ↦ by rwa [ZMod.natCast_zmod_val] at hu)
      refine ⟨((b.val / 2 : ℕ) : ZMod 16), ?_⟩
      have hnat : b.val = 2 * (b.val / 2) := by omega
      have hcast : (b.val : ZMod 16) = 2 * ((b.val / 2 : ℕ) : ZMod 16) := by
        rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, ← hnat]
      rwa [ZMod.natCast_zmod_val] at hcast
    have hc_ev : (2 : ZMod 16) ∣ c := by
      have hmod0 : c.val % 2 = 0 := by
        by_contra hodd
        have hcop : Nat.Coprime c.val 16 := by
          have : c.val % 2 = 1 := by omega
          exact (Nat.coprime_pow_right_iff (by norm_num : 0 < 4) c.val 2).mpr
            ((Nat.prime_two.coprime_iff_not_dvd.mpr (fun h2 ↦ by rw [Nat.dvd_iff_mod_eq_zero] at h2; omega)).symm)
        exact h.2 ((ZMod.isUnit_iff_coprime c.val 16).mpr hcop |> fun hu ↦ by rwa [ZMod.natCast_zmod_val] at hu)
      refine ⟨((c.val / 2 : ℕ) : ZMod 16), ?_⟩
      have hnat : c.val = 2 * (c.val / 2) := by omega
      have hcast : (c.val : ZMod 16) = 2 * ((c.val / 2 : ℕ) : ZMod 16) := by
        rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, ← hnat]
      rwa [ZMod.natCast_zmod_val] at hcast
    obtain ⟨b', hb'⟩ := hb_ev
    obtain ⟨c', hc'⟩ := hc_ev
    have h4 : (4 : ℤ) ∣ (a.val : ℤ) ^ 2 - d₀ := by
      have h1 : (a * a - (d₀ : ZMod 16)) = -(4 * (b' * c')) := by
        rw [hb', hc'] at hdet; linear_combination hdet
      have h2 : (4 : ZMod 16) ∣ (((a.val : ℤ) ^ 2 - d₀ : ℤ) : ZMod 16) := by
        refine ⟨-(b' * c'), ?_⟩
        push_cast; simpa [sq] using h1
      obtain ⟨q, hq⟩ := h2
      have h16 : (16 : ℤ) ∣ ((a.val : ℤ) ^ 2 - d₀) - 4 * q.val := by
        rw [show (16 : ℤ) = ((16 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast at hq ⊢
        rw [ZMod.natCast_zmod_val] at hq
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hq]; ring
      obtain ⟨s, hs⟩ := h16
      exact ⟨q.val + 4 * s, by linarith⟩
    obtain ⟨k, hk⟩ := h4
    have hsq4 : (a.val : ℤ) ^ 2 % 4 = 0 ∨ (a.val : ℤ) ^ 2 % 4 = 1 := by
      have := Int.emod_two_eq_zero_or_one (a.val : ℤ)
      rcases this with h0 | h1
      · left; obtain ⟨r, hr⟩ := Int.dvd_of_emod_eq_zero h0
        have : (a.val : ℤ) ^ 2 = 4 * r ^ 2 := by rw [hr]; ring
        omega
      · right; set t : ℤ := (a.val : ℤ) / 2
        have hodd : (a.val : ℤ) = 2 * t + 1 := by omega
        have : (a.val : ℤ) ^ 2 = 4 * (t ^ 2 + t) + 1 := by rw [hodd]; ring
        omega
    rcases hd₀ with h | h <;> rcases hsq4 with hs | hs <;> omega
  rcases hunit_or with ⟨ub, hub⟩ | ⟨uc, huc⟩
  · let P : (Matrix (Fin 2) (Fin 2) (ZMod 16))ˣ :=
      ⟨!![1, 0; a, b], !![1, 0; -a * ub.inv, ub.inv],
        by ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, ← hub]
           linear_combination -a * ub.val_inv,
        by ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, ← hub]
           ring⟩
    have hcomm : P.1 * Ω = !![0, 1; (d₀ : ZMod 16), 0] * P.1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, Matrix.mul_apply, Fin.sum_univ_two, h11, show Ω 0 0 = a from rfl,
          show Ω 0 1 = b from rfl, show Ω 1 0 = c from rfl]
      · exact hdet
      · ring
    exact ⟨P, by rw [hcomm, Matrix.mul_assoc, P.val_inv, Matrix.mul_one]⟩
  · let P : (Matrix (Fin 2) (Fin 2) (ZMod 16))ˣ :=
      ⟨!![0, 1; c, -a], !![a * uc.inv, uc.inv; 1, 0],
        by ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, ← huc]
           linear_combination a * uc.val_inv,
        by ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, ← huc]
           ring⟩
    have hcomm : P.1 * Ω = !![0, 1; (d₀ : ZMod 16), 0] * P.1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, Matrix.mul_apply, Fin.sum_univ_two, h11, show Ω 0 0 = a from rfl,
          show Ω 0 1 = b from rfl, show Ω 1 0 = c from rfl]
      · ring
      · linear_combination hdet
    exact ⟨P, by rw [hcomm, Matrix.mul_assoc, P.val_inv, Matrix.mul_one]⟩

/-- Local gluing at an even prime discriminant `P ∈ {-4, 8, -8}` when `2 ∣ n₁`. -/
private lemma even_gluing_p_dvd_n1_11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund)
    (hp2 : GrossTraceLocal.primeOfPrimeDiscr P = 2)
    {i₁ i₂ : Bool} {φ₁ : Emb11 D i₁} {φ₂ : Emb11 D i₂}
    {u₁ u₂ : B11} (hu₁ : u₁ ∈ bimod11 i₁ i₂) (hu₂ : u₂ ∈ bimod11 i₁ i₂)
    (hc₁ : φ₁.1 ⟨0, 1⟩ * u₁ = u₁ * φ₂.1 ⟨0, 1⟩)
    (hc₂ : φ₁.1 ⟨0, 1⟩ * (u₂ * j11) = -(u₂ * j11) * φ₂.1 ⟨0, 1⟩)
    {n₁ n₂ m : ℕ} (hn₁ : nrd u₁ = nrdScale11 i₁ i₂ * (n₁ : ℚ))
    (hn₂ : nrd u₂ = nrdScale11 i₁ i₂ * (n₂ : ℚ))
    (hsum : n₁ + 11 * n₂ = m * D.natAbs) (h2n1 : 2 ∣ n₁) :
    ∃ z ∈ bimod11 i₁ i₂, φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11) = P • z := by
  have hP_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  have hP_even : P = -4 ∨ P = 8 ∨ P = -8 := by
    have h := (TauCeti.Multiquadratic.isPrimeDiscriminant_iff.mp hP_pd)
    rcases h with h1 | h2
    · exact (TauCeti.Multiquadratic.isEvenPrimeDiscriminant_iff.mp h1)
    · exfalso
      obtain ⟨q, hq_prime, hq_odd, rfl⟩ := h2
      have hodd : Odd (TauCeti.Multiquadratic.oddPrimeDiscriminant q).natAbs := by
        rw [TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs q]; exact hq_odd
      obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP_pd
      rw [hp2] at hkP_eq
      have : 2 ∣ (TauCeti.Multiquadratic.oddPrimeDiscriminant q).natAbs := by
        rw [hkP_eq]; exact dvd_pow_self 2 (by omega)
      obtain ⟨r, hr⟩ := hodd; obtain ⟨s, hs⟩ := this; omega
  have hP_dvd_D : P ∣ D := dvd_of_mem_primeDiscrsOf11 hD_fund hP
  have h4D : (4 : ℤ) ∣ D := dvd_trans (by rcases hP_even with rfl | rfl | rfl <;> norm_num) hP_dvd_D
  obtain ⟨d₀, hd₀⟩ := h4D
  have hd₀_mod4 : d₀ % 4 = 2 ∨ d₀ % 4 = 3 := by
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨hmod, _⟩ | ⟨_, _, h4⟩
    · omega
    · have : D / 4 = d₀ := by omega
      rw [this] at h4; exact h4
  -- `ωₖ = φₖ ⟨0, 1/2⟩ ∈ O11 iₖ` satisfies `2 • ωₖ = δₖ`, `ωₖ.re = 0`, `ωₖ² = d₀`!
  have hω_mem : ∀ (i : Bool) (φ : Emb11 D i), φ.1 ⟨0, 1 / 2⟩ ∈ O11 i := fun i φ ↦ by
    have h1 : (⟨0, 1 / 2⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) =
        omegaD D - ⟨((2 * d₀ : ℤ) : ℚ), 0⟩ := by
      apply QuadraticAlgebra.ext
      · simp only [omegaD, QuadraticAlgebra.re_sub, hd₀]; push_cast; ring
      · simp only [omegaD, QuadraticAlgebra.im_sub]; ring
    rw [h1, map_sub]
    have h2 : φ.1 ⟨((2 * d₀ : ℤ) : ℚ), 0⟩ = ((2 * d₀ : ℤ) : B11) := by
      change φ.1 (algebraMap ℚ _ ((2 * d₀ : ℤ) : ℚ)) = _
      rw [AlgHom.commutes]; ext <;> simp
    rw [h2]
    exact (O11 i).sub_mem φ.2 (intCast_mem (O11 i) (2 * d₀))
  set ω₁ := φ₁.1 ⟨0, 1 / 2⟩
  set ω₂ := φ₂.1 ⟨0, 1 / 2⟩
  have hω₁ : ω₁ ∈ O11 i₁ := hω_mem i₁ φ₁
  have hω₂ : ω₂ ∈ O11 i₂ := hω_mem i₂ φ₂
  have hδ₁_eq : φ₁.1 ⟨0, 1⟩ = (2 : ℤ) • ω₁ := by
    have : (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = (2 : ℤ) • ⟨0, 1 / 2⟩ := by
      rw [two_zsmul]; ext <;> norm_num
    rw [this, map_zsmul]
  have hδ₂_eq : φ₂.1 ⟨0, 1⟩ = (2 : ℤ) • ω₂ := by
    have : (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = (2 : ℤ) • ⟨0, 1 / 2⟩ := by
      rw [two_zsmul]; ext <;> norm_num
    rw [this, map_zsmul]
  have hω_sq : ∀ (i : Bool) (φ : Emb11 D i), φ.1 ⟨0, 1 / 2⟩ * φ.1 ⟨0, 1 / 2⟩ = (d₀ : B11) := fun i φ ↦ by
    rw [← map_mul]
    have : (⟨0, 1 / 2⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) * ⟨0, 1 / 2⟩ =
        algebraMap ℚ _ (d₀ : ℚ) := by
      change (⟨0, 1 / 2⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) * ⟨0, 1 / 2⟩ = ⟨(d₀ : ℚ), 0⟩
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_mul, hd₀]; push_cast; ring
      · simp only [QuadraticAlgebra.im_mul]; ring
    rw [this, AlgHom.commutes]; ext <;> simp
  have hω_tr : ∀ (i : Bool) (φ : Emb11 D i) (hω : φ.1 ⟨0, 1 / 2⟩ ∈ O11 i),
      mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) (by cases i <;> exact hω) 0 0 +
      mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) (by cases i <;> exact hω) 1 1 = 0 := by
    intro i φ hω
    set Ω := mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) (by cases i <;> exact hω)
    have h1_mem : (1 : B11) ∈ bimod11 i i := by cases i <;> [exact O1.one_mem; exact O2.one_mem]
    have h1_mu : mu11_16 i i 1 h1_mem = 1 := mu11_16_one i
    have hn_ω : nrd (φ.1 ⟨0, 1 / 2⟩) = nrdScale11 i i * ((-d₀).natAbs : ℚ) := by
      rw [nrd_algHom_B11 hD_neg φ.1 ⟨0, 1 / 2⟩, show nrdScale11 i i = 1 by simp [nrdScale11], one_mul]
      have hpos : 0 < -d₀ := by omega
      have h1 : ((-d₀).natAbs : ℤ) = -d₀ := Int.natAbs_of_nonneg hpos.le
      have h2 : (((-d₀).natAbs : ℤ) : ℚ) = ((-d₀ : ℤ) : ℚ) := by rw [h1]
      rw [Int.cast_natCast, Int.cast_neg] at h2
      rw [h2, hd₀]; push_cast; ring
    have hn_1ω : nrd (1 + φ.1 ⟨0, 1 / 2⟩) = nrdScale11 i i * ((1 - d₀).natAbs : ℚ) := by
      have : (1 : B11) + φ.1 ⟨0, 1 / 2⟩ = φ.1 ⟨1, 1 / 2⟩ := by
        have hsum1 : (⟨1, 1 / 2⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = 1 + ⟨0, 1 / 2⟩ := by
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_one]; ring
          · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_one]; ring
        rw [hsum1, map_add, map_one]
      rw [this, nrd_algHom_B11 hD_neg φ.1 ⟨1, 1 / 2⟩, show nrdScale11 i i = 1 by simp [nrdScale11], one_mul]
      have hpos : 0 < 1 - d₀ := by omega
      have h1 : ((1 - d₀).natAbs : ℤ) = 1 - d₀ := Int.natAbs_of_nonneg hpos.le
      have h2 : (((1 - d₀).natAbs : ℤ) : ℚ) = ((1 - d₀ : ℤ) : ℚ) := by rw [h1]
      rw [Int.cast_natCast, Int.cast_sub, Int.cast_one] at h2
      rw [h2, hd₀]; push_cast; ring
    have hdet_ω : Ω.det = -(d₀ : ZMod 16) := by
      have h := det_mu11_16 i i (by cases i <;> exact hω) hn_ω
      have hu : uScale11_16 i i = 1 := by cases i <;> rfl
      rw [hu, one_mul] at h
      have hpos : 0 < -d₀ := by omega
      have hnat : ((-d₀).natAbs : ℤ) = -d₀ := Int.natAbs_of_nonneg hpos.le
      rw [h, ← Int.cast_natCast, hnat, Int.cast_neg]
    have hdet_1ω : (1 + Ω).det = 1 - (d₀ : ZMod 16) := by
      have hω_bi : φ.1 ⟨0, 1 / 2⟩ ∈ bimod11 i i := by cases i <;> exact hω
      have h := det_mu11_16 i i ((bimod11 i i).add_mem h1_mem hω_bi) hn_1ω
      rw [mu11_16_add i i h1_mem hω_bi, h1_mu] at h
      have hu : uScale11_16 i i = 1 := by cases i <;> rfl
      rw [hu, one_mul] at h
      have hpos : 0 < 1 - d₀ := by omega
      have hnat : ((1 - d₀).natAbs : ℤ) = 1 - d₀ := Int.natAbs_of_nonneg hpos.le
      rw [h, ← Int.cast_natCast, hnat, Int.cast_sub, Int.cast_one]
    have hexp : (1 + Ω).det = 1 + (Ω 0 0 + Ω 1 1) + Ω.det := by
      simp [Matrix.det_fin_two]; ring
    linear_combination hdet_1ω - hexp - hdet_ω
  have hω_sq_mu : ∀ (i : Bool) (φ : Emb11 D i) (hω : φ.1 ⟨0, 1 / 2⟩ ∈ O11 i),
      mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) (by cases i <;> exact hω) *
      mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) (by cases i <;> exact hω) =
      (d₀ : ZMod 16) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 16)) := by
    intro i φ hω
    rw [← mu11_16_mul_left i i hω (by cases i <;> exact hω)]
    have h1_mem : (1 : B11) ∈ bimod11 i i := by cases i <;> [exact O1.one_mem; exact O2.one_mem]
    have h1_mu : mu11_16 i i 1 h1_mem = 1 := mu11_16_one i
    have heq : φ.1 ⟨0, 1 / 2⟩ * φ.1 ⟨0, 1 / 2⟩ = d₀ • (1 : B11) := by
      rw [hω_sq i φ]; simp
    have hω_bi : φ.1 ⟨0, 1 / 2⟩ ∈ bimod11 i i := by cases i <;> exact hω
    have hmu : mu11_16 i i (φ.1 ⟨0, 1 / 2⟩ * φ.1 ⟨0, 1 / 2⟩) (O11_mul_bimod11 i i hω hω_bi) =
        mu11_16 i i (d₀ • (1 : B11)) ((bimod11 i i).zsmul_mem h1_mem d₀) := by
      congr 1
    rw [hmu, mu11_16_zsmul i i d₀ h1_mem, h1_mu]
  set Ω₁ := mu11_16 i₁ i₁ ω₁ (by cases i₁ <;> exact hω₁)
  set Ω₂ := mu11_16 i₂ i₂ ω₂ (by cases i₂ <;> exact hω₂)
  obtain ⟨P₁, hP₁⟩ := exists_conj_omega0_16 hd₀_mod4 Ω₁ (hω_tr i₁ φ₁ hω₁) (hω_sq_mu i₁ φ₁ hω₁)
  obtain ⟨P₂, hP₂⟩ := exists_conj_omega0_16 hd₀_mod4 Ω₂ (hω_tr i₂ φ₂ hω₂) (hω_sq_mu i₂ φ₂ hω₂)
  set Ω₀ : Matrix (Fin 2) (Fin 2) (ZMod 16) := !![0, 1; (d₀ : ZMod 16), 0]
  have hu₂j_mem : u₂ * j11 ∈ bimod11 i₁ i₂ := bimod11_mul_O11 i₁ i₂ hu₂ (j11_mem_O11 i₂)
  set U₁ := P₁.1 * mu11_16 i₁ i₂ u₁ hu₁ * P₂.inv
  set U₂ := P₁.1 * mu11_16 i₁ i₂ (u₂ * j11) hu₂j_mem * P₂.inv
  have hω₁_u₁ : ω₁ * u₁ = u₁ * ω₂ := by
    have h1 := hc₁; rw [hδ₁_eq, hδ₂_eq, smul_mul_assoc, mul_smul_comm] at h1
    have h2 := congrArg ((1 / 2 : ℚ) • ·) h1
    have h3 : ∀ x : B11, (1 / 2 : ℚ) • ((2 : ℤ) • x) = x := fun x ↦ by
      rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_ofNat, smul_smul]; norm_num
    rw [h3, h3] at h2; exact h2
  have hω₁_u₂ : ω₁ * (u₂ * j11) = -(u₂ * j11) * ω₂ := by
    have h1 := hc₂; rw [hδ₁_eq, hδ₂_eq, smul_mul_assoc, neg_mul, mul_smul_comm] at h1
    have h2 := congrArg ((1 / 2 : ℚ) • ·) h1
    have h3 : ∀ x : B11, (1 / 2 : ℚ) • ((2 : ℤ) • x) = x := fun x ↦ by
      rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_ofNat, smul_smul]; norm_num
    rw [h3, smul_neg, h3] at h2
    rwa [neg_mul]
  have hU₁_comm : Ω₀ * U₁ = U₁ * Ω₀ := by
    have h1 : Ω₁ * mu11_16 i₁ i₂ u₁ hu₁ = mu11_16 i₁ i₂ u₁ hu₁ * Ω₂ := by
      rw [← mu11_16_mul_left i₁ i₂ hω₁ hu₁, ← mu11_16_mul_right i₁ i₂ hu₁ hω₂]; congr 1
    calc Ω₀ * U₁ = (P₁.1 * Ω₁ * P₁.inv) * (P₁.1 * mu11_16 i₁ i₂ u₁ hu₁ * P₂.inv) := by rw [hP₁]
      _ = P₁.1 * (Ω₁ * mu11_16 i₁ i₂ u₁ hu₁) * P₂.inv := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P₁.inv P₁.1, P₁.inv_val, Matrix.one_mul]
      _ = P₁.1 * (mu11_16 i₁ i₂ u₁ hu₁ * Ω₂) * P₂.inv := by rw [h1]
      _ = U₁ * Ω₀ := by
          dsimp only [U₁]; rw [← hP₂]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P₂.inv P₂.1, P₂.inv_val, Matrix.one_mul]
  have hU₂_anti : Ω₀ * U₂ = -(U₂ * Ω₀) := by
    have h1 : Ω₁ * mu11_16 i₁ i₂ (u₂ * j11) hu₂j_mem = -(mu11_16 i₁ i₂ (u₂ * j11) hu₂j_mem * Ω₂) := by
      rw [← mu11_16_mul_left i₁ i₂ hω₁ hu₂j_mem, ← mu11_16_mul_right i₁ i₂ hu₂j_mem hω₂]
      have hneg : mu11_16 i₁ i₂ (-(u₂ * j11 * ω₂)) ((bimod11 i₁ i₂).neg_mem (bimod11_mul_O11 i₁ i₂ hu₂j_mem hω₂)) =
          -mu11_16 i₁ i₂ (u₂ * j11 * ω₂) (bimod11_mul_O11 i₁ i₂ hu₂j_mem hω₂) := by
        have h1' := mu11_16_zsmul i₁ i₂ (-1) (bimod11_mul_O11 i₁ i₂ hu₂j_mem hω₂)
        have h2' : mu11_16 i₁ i₂ (-(u₂ * j11 * ω₂)) ((bimod11 i₁ i₂).neg_mem (bimod11_mul_O11 i₁ i₂ hu₂j_mem hω₂)) =
            mu11_16 i₁ i₂ ((-1 : ℤ) • (u₂ * j11 * ω₂)) ((bimod11 i₁ i₂).zsmul_mem (bimod11_mul_O11 i₁ i₂ hu₂j_mem hω₂) (-1)) := by
          congr 1; simp
        rw [h2', h1']; simp
      rw [← hneg]; congr 1; simpa [neg_mul] using hω₁_u₂
    calc Ω₀ * U₂ = (P₁.1 * Ω₁ * P₁.inv) * (P₁.1 * mu11_16 i₁ i₂ (u₂ * j11) hu₂j_mem * P₂.inv) := by rw [hP₁]
      _ = P₁.1 * (Ω₁ * mu11_16 i₁ i₂ (u₂ * j11) hu₂j_mem) * P₂.inv := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P₁.inv P₁.1, P₁.inv_val, Matrix.one_mul]
      _ = P₁.1 * (-(mu11_16 i₁ i₂ (u₂ * j11) hu₂j_mem * Ω₂)) * P₂.inv := by rw [h1]
      _ = -(U₂ * Ω₀) := by
          dsimp only [U₂]; rw [← hP₂]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc P₂.inv P₂.1, P₂.inv_val, Matrix.one_mul]
  -- Extract coordinates `U₁ = !![x, y; d₀*y, x]`, `U₂ = !![u, v; -d₀*v, -u]`!
  set x := U₁ 0 0; set y := U₁ 0 1
  set u := U₂ 0 0; set v := U₂ 0 1
  have hU₁_10 : U₁ 1 0 = (d₀ : ZMod 16) * y := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 16) ↦ M 0 0) hU₁_comm
    simpa [Ω₀, Matrix.mul_apply, Fin.sum_univ_two, x, y, mul_comm] using this
  have hU₁_11 : U₁ 1 1 = x := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 16) ↦ M 0 1) hU₁_comm
    simpa [Ω₀, Matrix.mul_apply, Fin.sum_univ_two, x, y] using this
  have hU₂_10 : U₂ 1 0 = -((d₀ : ZMod 16) * v) := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 16) ↦ M 0 0) hU₂_anti
    simpa [Ω₀, Matrix.mul_apply, Fin.sum_univ_two, u, v, mul_comm] using this
  have hU₂_11 : U₂ 1 1 = -u := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 16) ↦ M 0 1) hU₂_anti
    simpa [Ω₀, Matrix.mul_apply, Fin.sum_univ_two, u, v] using this
  have hdet_U1 : U₁.det = P₁.1.det * uScale11_16 i₁ i₂ * P₂.inv.det * (n₁ : ZMod 16) := by
    simp only [U₁, Matrix.det_mul, det_mu11_16 i₁ i₂ hu₁ hn₁]; ring
  have hdet_U2 : U₂.det = P₁.1.det * uScale11_16 i₁ i₂ * P₂.inv.det * (11 * (n₂ : ZMod 16)) := by
    have hn₂j : nrd (u₂ * j11) = nrdScale11 i₁ i₂ * ((11 * n₂ : ℕ) : ℚ) := by
      rw [nrd_mul_B11, hn₂, nrd_j11]; push_cast; ring
    simp only [U₂, Matrix.det_mul, det_mu11_16 i₁ i₂ hu₂j_mem hn₂j, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hdet_U1_xy : U₁.det = x ^ 2 - (d₀ : ZMod 16) * y ^ 2 := by
    simp [Matrix.det_fin_two, x, y, hU₁_10, hU₁_11]; ring
  have hdet_U2_uv : U₂.det = -(u ^ 2 - (d₀ : ZMod 16) * v ^ 2) := by
    simp [Matrix.det_fin_two, u, v, hU₂_10, hU₂_11]; ring
  have hP_pos : P.natAbs ∣ 16 ∧ (∃ z ∈ bimod11 i₁ i₂, φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11) = P • z) ↔
      P.natAbs ∣ 16 ∧ ∀ r c : Fin 2, ((P.natAbs : ℤ) : ZMod 16) ∣ ((2 : ZMod 16) • (Ω₀ * (U₁ + U₂))) r c := by
    have hdiv16 : P.natAbs ∣ 16 := by rcases hP_even with rfl | rfl | rfl <;> norm_num
    have hsign : (∃ z ∈ bimod11 i₁ i₂, φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11) = P • z) ↔
        (∃ z ∈ bimod11 i₁ i₂, φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11) = (P.natAbs : ℤ) • z) := by
      rcases Int.natAbs_eq P with h | h
      · exact ⟨fun ⟨z, hz, heq⟩ ↦ ⟨z, hz, by rwa [← h]⟩, fun ⟨z, hz, heq⟩ ↦ ⟨z, hz, by rwa [h]⟩⟩
      · exact ⟨fun ⟨z, hz, heq⟩ ↦ ⟨-z, (bimod11 i₁ i₂).neg_mem hz, by rw [smul_neg, ← neg_smul, ← h]; exact heq⟩,
          fun ⟨z, hz, heq⟩ ↦ ⟨-z, (bimod11 i₁ i₂).neg_mem hz, by rw [h, neg_smul, smul_neg, neg_neg]; exact heq⟩⟩
    have hmem_lhs : φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11) ∈ bimod11 i₁ i₂ := by
      rw [hδ₁_eq, smul_mul_assoc]
      exact (bimod11 i₁ i₂).zsmul_mem (O11_mul_bimod11 i₁ i₂ hω₁ ((bimod11 i₁ i₂).add_mem hu₁ hu₂j_mem)) 2
    have hmu_eq : P₁.1 * mu11_16 i₁ i₂ (φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11)) hmem_lhs * P₂.inv =
        (2 : ZMod 16) • (Ω₀ * (U₁ + U₂)) := by
      have h1 : mu11_16 i₁ i₂ (φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11)) hmem_lhs =
          (2 : ZMod 16) • (Ω₁ * (mu11_16 i₁ i₂ u₁ hu₁ + mu11_16 i₁ i₂ (u₂ * j11) hu₂j_mem)) := by
        have h2 : φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11) = (2 : ℤ) • (ω₁ * (u₁ + u₂ * j11)) := by
          rw [hδ₁_eq, smul_mul_assoc]
        have h3 := mu11_16_zsmul i₁ i₂ 2 (x := ω₁ * (u₁ + u₂ * j11))
          (O11_mul_bimod11 i₁ i₂ hω₁ ((bimod11 i₁ i₂).add_mem hu₁ hu₂j_mem))
        have h4 : mu11_16 i₁ i₂ (φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11)) hmem_lhs =
            mu11_16 i₁ i₂ ((2 : ℤ) • (ω₁ * (u₁ + u₂ * j11)))
              ((bimod11 i₁ i₂).zsmul_mem (O11_mul_bimod11 i₁ i₂ hω₁ ((bimod11 i₁ i₂).add_mem hu₁ hu₂j_mem)) 2) := by
          congr 1
        rw [h4, h3, mu11_16_mul_left i₁ i₂ hω₁ ((bimod11 i₁ i₂).add_mem hu₁ hu₂j_mem),
          mu11_16_add]; norm_cast
      rw [h1, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc P₁.1 * (Ω₁ * (mu11_16 i₁ i₂ u₁ hu₁ + mu11_16 i₁ i₂ (u₂ * j11) hu₂j_mem)) * P₂.inv
          = (P₁.1 * Ω₁ * P₁.inv) * (P₁.1 * (mu11_16 i₁ i₂ u₁ hu₁ + mu11_16 i₁ i₂ (u₂ * j11) hu₂j_mem) * P₂.inv) := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P₁.inv P₁.1, P₁.inv_val, Matrix.one_mul]
        _ = Ω₀ * (U₁ + U₂) := by rw [hP₁, Matrix.mul_add, Matrix.add_mul]
    rw [hsign, mu11_16_dvd_iff i₁ i₂ hmem_lhs P.natAbs hdiv16]
    refine ⟨fun ⟨_, h⟩ ↦ ⟨hdiv16, ?_⟩, fun ⟨_, h⟩ ↦ ⟨hdiv16, ?_⟩⟩
    · rw [← hmu_eq]
      intro r c
      simp only [Matrix.mul_apply]
      refine Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left ?_ _
      exact Finset.dvd_sum fun l _ ↦ dvd_mul_of_dvd_right (h l k) _
    · have hinv : mu11_16 i₁ i₂ (φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11)) hmem_lhs =
          P₁.inv * ((2 : ZMod 16) • (Ω₀ * (U₁ + U₂))) * P₂.1 := by
        rw [← hmu_eq]
        simp only [Matrix.mul_assoc, P₂.inv_val, Matrix.mul_one]
        rw [← Matrix.mul_assoc P₁.inv P₁.1, P₁.inv_val, Matrix.one_mul]
      rw [hinv]
      intro r c
      simp only [Matrix.mul_apply]
      refine Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left ?_ _
      exact Finset.dvd_sum fun l _ ↦ dvd_mul_of_dvd_right (h l k) _
  -- Now prove `∀ r c, (P.natAbs : ZMod 16) ∣ (2 • (Ω₀ * (U₁ + U₂))) r c`!
  refine (hP_pos.mpr ⟨by rcases hP_even with rfl | rfl | rfl <;> norm_num, ?_⟩).2
  have hM_entries : (2 : ZMod 16) • (Ω₀ * (U₁ + U₂)) =
      !![2 * ((d₀ : ZMod 16) * (y - v)), 2 * (x - u);
         2 * ((d₀ : ZMod 16) * (x + u)), 2 * ((d₀ : ZMod 16) * (y + v))] := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [Ω₀, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        x, y, u, v, hU₁_10, hU₁_11, hU₂_10, hU₂_11] <;> ring
  rw [hM_entries]
  have hsum_P : ((P.natAbs : ℤ) : ZMod 16) ∣ (x ^ 2 - (d₀ : ZMod 16) * y ^ 2) - (u ^ 2 - (d₀ : ZMod 16) * v ^ 2) := by
    have h1 : (x ^ 2 - (d₀ : ZMod 16) * y ^ 2) - (u ^ 2 - (d₀ : ZMod 16) * v ^ 2) =
        P₁.1.det * uScale11_16 i₁ i₂ * P₂.inv.det * ((n₁ : ZMod 16) + 11 * (n₂ : ZMod 16)) := by
      have h1' : x ^ 2 - (d₀ : ZMod 16) * y ^ 2 = P₁.1.det * uScale11_16 i₁ i₂ * P₂.inv.det * (n₁ : ZMod 16) :=
        hdet_U1_xy.symm.trans hdet_U1
      have h2' : -(u ^ 2 - (d₀ : ZMod 16) * v ^ 2) = P₁.1.det * uScale11_16 i₁ i₂ * P₂.inv.det * (11 * (n₂ : ZMod 16)) :=
        hdet_U2_uv.symm.trans hdet_U2
      linear_combination h1' + h2'
    have h2 : ((P.natAbs : ℤ) : ZMod 16) ∣ ((n₁ : ZMod 16) + 11 * (n₂ : ZMod 16)) := by
      have hP_mn : P.natAbs ∣ m * D.natAbs := dvd_mul_of_dvd_right (Int.natAbs_dvd_natAbs.mpr hP_dvd_D) m
      rw [← hsum] at hP_mn
      obtain ⟨q, hq⟩ := hP_mn
      refine ⟨(q : ZMod 16), ?_⟩
      have : ((n₁ + 11 * n₂ : ℕ) : ZMod 16) = ((P.natAbs * q : ℕ) : ZMod 16) := by rw [hq]
      simpa using this
    rw [h1]; exact dvd_mul_of_dvd_right h2 _
  have h2_det1 : (2 : ZMod 16) ∣ x ^ 2 - (d₀ : ZMod 16) * y ^ 2 := by
    rw [← hdet_U1_xy, hdet_U1]
    obtain ⟨q, rfl⟩ := h2n1
    exact dvd_mul_of_dvd_right ⟨(q : ZMod 16), by push_cast; rfl⟩ _
  rcases hP_even with rfl | rfl | rfl
  · -- `P = -4`, `d₀ % 4 = 3`: check in `ZMod 4`!
    have hd₀_3 : d₀ % 4 = 3 := by
      rcases hd₀_mod4 with h2 | h3
      · exfalso
        have h8D : (8 : ℤ) ∣ D := by omega
        have hD_prod := GrossGenus.primeDiscrsOf_prod hD_fund
        have hD' : (∏ Q ∈ (GrossGenus.primeDiscrsOf hD_fund).erase (-4), Q) * (-4) = D := by
          rw [mul_comm, Finset.mul_prod_erase (GrossGenus.primeDiscrsOf hD_fund) (fun x ↦ x) hP, hD_prod]
        have hD'_odd : Odd (∏ Q ∈ (GrossGenus.primeDiscrsOf hD_fund).erase (-4), Q) := by
          have : ∀ S : Finset ℤ, (∀ Q ∈ S, Odd Q) → Odd (∏ Q ∈ S, Q) := by
            intro S; induction S using Finset.induction with
            | empty => intro _; exact odd_one
            | @insert Q S₀ hQ ih =>
              intro h; rw [Finset.prod_insert hQ]
              exact (h Q (Finset.mem_insert_self Q S₀)).mul (ih fun R hR ↦ h R (Finset.mem_insert_of_mem hR))
          refine this _ fun Q hQ ↦ ?_
          have hQ_mem := Finset.mem_of_mem_erase hQ
          have hQ_ne : Q ≠ -4 := Finset.ne_of_mem_erase hQ
          have hcop := GrossGenus.isCoprime_of_mem_primeDiscrsOf hD_fund hP hQ_mem hQ_ne.symm
          obtain ⟨a, b, hab⟩ := hcop
          have h2nd : ¬ (2 : ℤ) ∣ Q := fun ⟨r, hr⟩ ↦ by
            have : 2 * (b * r - 2 * a) = 1 := by rw [hr] at hab; linarith
            omega
          exact ⟨(Q - 1) / 2, by omega⟩
        obtain ⟨r, hr⟩ := hD'_odd; rw [hr] at hD'; omega
      · exact h3
    have hfin : ∀ (x' y' u' v' : ZMod 4),
        (x' ^ 2 + y' ^ 2 = u' ^ 2 + v' ^ 2) → (2 : ZMod 4) ∣ (x' ^ 2 + y' ^ 2) →
        (2 : ZMod 4) ∣ (x' - u') ∧ (2 : ZMod 4) ∣ (y' - v') := by decide
    let f4 : ZMod 16 →+* ZMod 4 := ZMod.castHom (by norm_num) (ZMod 4)
    have hd₀_f4 : f4 (d₀ : ZMod 16) = -1 := by
      have : (d₀ : ZMod 4) = -1 := by
        rw [show (-1 : ZMod 4) = ((3 : ℤ) : ZMod 4) from rfl, ZMod.intCast_eq_intCast_iff, Int.ModEq]
        omega
      simpa [f4] using this
    have heq4 : f4 x ^ 2 + f4 y ^ 2 = f4 u ^ 2 + f4 v ^ 2 := by
      obtain ⟨q, hq⟩ := hsum_P
      have h1 := congrArg f4 hq
      simp only [map_sub, map_mul, map_pow, hd₀_f4] at h1
      have h40 : f4 ((((-4 : ℤ).natAbs : ℕ) : ℤ) : ZMod 16) = 0 := rfl
      rw [h40, zero_mul] at h1
      linear_combination h1
    have h2_4 : (2 : ZMod 4) ∣ f4 x ^ 2 + f4 y ^ 2 := by
      obtain ⟨q, hq⟩ := h2_det1
      have h1 := congrArg f4 hq
      simp only [map_sub, map_mul, map_pow, map_ofNat, hd₀_f4] at h1
      exact ⟨f4 q, by linear_combination h1⟩
    obtain ⟨hxu, hyv⟩ := hfin (f4 x) (f4 y) (f4 u) (f4 v) heq4 h2_4
    have h2_lift : ∀ a : ZMod 16, (2 : ZMod 4) ∣ f4 a → (2 : ZMod 16) ∣ a := by
      intro a ⟨q, hq⟩
      have hmod0 : a.val % 2 = 0 := by
        have h1 : (a.val : ZMod 4) = 2 * q := by simpa [f4] using hq
        have h2 : (4 : ℤ) ∣ (a.val : ℤ) - 2 * q.val := by
          rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp [h1]
        omega
      refine ⟨((a.val / 2 : ℕ) : ZMod 16), ?_⟩
      have hnat : a.val = 2 * (a.val / 2) := by omega
      have hcast : (a.val : ZMod 16) = 2 * ((a.val / 2 : ℕ) : ZMod 16) := by
        rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, ← hnat]
      rwa [ZMod.natCast_zmod_val] at hcast
    have hxu16 : (2 : ZMod 16) ∣ x - u := h2_lift (x - u) (by simpa [map_sub] using hxu)
    have hyv16 : (2 : ZMod 16) ∣ y - v := h2_lift (y - v) (by simpa [map_sub] using hyv)
    have hxpu16 : (2 : ZMod 16) ∣ x + u := by
      have : x + u = (x - u) + 2 * u := by ring
      rw [this]; exact dvd_add hxu16 ⟨u, rfl⟩
    have hypv16 : (2 : ZMod 16) ∣ y + v := by
      have : y + v = (y - v) + 2 * v := by ring
      rw [this]; exact dvd_add hyv16 ⟨v, rfl⟩
    intro r c; fin_cases r <;> fin_cases c
    · obtain ⟨q, hq⟩ := hyv16; refine ⟨(d₀ : ZMod 16) * q, ?_⟩
      change 2 * ((d₀ : ZMod 16) * (y - v)) = 4 * ((d₀ : ZMod 16) * q); rw [hq]; ring
    · obtain ⟨q, hq⟩ := hxu16; refine ⟨q, ?_⟩
      change 2 * (x - u) = 4 * q; rw [hq]; ring
    · obtain ⟨q, hq⟩ := hxpu16; refine ⟨(d₀ : ZMod 16) * q, ?_⟩
      change 2 * ((d₀ : ZMod 16) * (x + u)) = 4 * ((d₀ : ZMod 16) * q); rw [hq]; ring
    · obtain ⟨q, hq⟩ := hypv16; refine ⟨(d₀ : ZMod 16) * q, ?_⟩
      change 2 * ((d₀ : ZMod 16) * (y + v)) = 4 * ((d₀ : ZMod 16) * q); rw [hq]; ring
  all_goals
    -- `P = 8` or `P = -8`: `d₀ % 4 = 2`, fast 3-step `ZMod 8` check!
    have hd₀_2 : d₀ % 4 = 2 := by
      have h2d₀ : (2 : ℤ) ∣ d₀ := by obtain ⟨q, hq⟩ := hP_dvd_D; omega
      rcases hd₀_mod4 with h2 | h3
      · exact h2
      · exfalso; obtain ⟨q, hq⟩ := h2d₀; omega
    let f8 : ZMod 16 →+* ZMod 8 := ZMod.castHom (by norm_num) (ZMod 8)
    have hd₀_f8 : f8 (d₀ : ZMod 16) = 2 ∨ f8 (d₀ : ZMod 16) = 6 := by
      have : d₀ % 8 = 2 ∨ d₀ % 8 = 6 := by omega
      rcases this with h | h
      · left
        have : (d₀ : ZMod 8) = ((2 : ℤ) : ZMod 8) := by
          rw [ZMod.intCast_eq_intCast_iff, Int.ModEq]; omega
        simpa [f8] using this
      · right
        have : (d₀ : ZMod 8) = ((6 : ℤ) : ZMod 8) := by
          rw [ZMod.intCast_eq_intCast_iff, Int.ModEq]; omega
        simpa [f8] using this
    have heq8 : f8 x ^ 2 - f8 (d₀ : ZMod 16) * f8 y ^ 2 =
        f8 u ^ 2 - f8 (d₀ : ZMod 16) * f8 v ^ 2 := by
      obtain ⟨q, hq⟩ := hsum_P
      have hP8 : f8 ((8 : ℤ) : ZMod 16) = 0 := rfl
      have h1' : f8 (x ^ 2 - (d₀ : ZMod 16) * y ^ 2 - (u ^ 2 - (d₀ : ZMod 16) * v ^ 2)) =
          f8 ((8 : ℤ) : ZMod 16) * f8 q := by
        simpa [map_mul] using congrArg f8 hq
      rw [hP8, zero_mul] at h1'
      simp only [map_sub, map_mul, map_pow] at h1'
      exact sub_eq_zero.mp h1'
    have h2_8 : (2 : ZMod 8) ∣ f8 x ^ 2 - f8 (d₀ : ZMod 16) * f8 y ^ 2 := by
      obtain ⟨q, hq⟩ := h2_det1
      have h1 := congrArg f8 hq
      simp only [map_sub, map_mul, map_pow, map_ofNat] at h1
      exact ⟨f8 q, h1⟩
    have h2x8 : (2 : ZMod 8) ∣ f8 x := by
      have haux : ∀ a b : ZMod 8, (2 : ZMod 8) ∣ a ^ 2 - 2 * b → (2 : ZMod 8) ∣ a := by decide
      rcases hd₀_f8 with hd | hd
      · rw [hd] at h2_8; exact haux (f8 x) (f8 y ^ 2) h2_8
      · rw [hd] at h2_8
        have h6 : (6 : ZMod 8) * f8 y ^ 2 = 2 * (3 * f8 y ^ 2) := by ring
        rw [h6] at h2_8; exact haux (f8 x) (3 * f8 y ^ 2) h2_8
    have h2u8 : (2 : ZMod 8) ∣ f8 u := by
      have h2_8' : (2 : ZMod 8) ∣ f8 u ^ 2 - f8 (d₀ : ZMod 16) * f8 v ^ 2 := heq8 ▸ h2_8
      have haux : ∀ a b : ZMod 8, (2 : ZMod 8) ∣ a ^ 2 - 2 * b → (2 : ZMod 8) ∣ a := by decide
      rcases hd₀_f8 with hd | hd
      · rw [hd] at h2_8'; exact haux (f8 u) (f8 v ^ 2) h2_8'
      · rw [hd] at h2_8'
        have h6 : (6 : ZMod 8) * f8 v ^ 2 = 2 * (3 * f8 v ^ 2) := by ring
        rw [h6] at h2_8'; exact haux (f8 u) (3 * f8 v ^ 2) h2_8'
    have h4sq : ∀ a : ZMod 8, (2 : ZMod 8) ∣ a → (4 : ZMod 8) ∣ a ^ 2 := by decide
    have hyv_even : (2 : ZMod 8) ∣ f8 y - f8 v := by
      have h4diff : (4 : ZMod 8) ∣ f8 (d₀ : ZMod 16) * (f8 y ^ 2 - f8 v ^ 2) := by
        have h1 : f8 (d₀ : ZMod 16) * (f8 y ^ 2 - f8 v ^ 2) = f8 x ^ 2 - f8 u ^ 2 := by linear_combination -heq8
        rw [h1]; exact dvd_sub (h4sq _ h2x8) (h4sq _ h2u8)
      have haux : ∀ y' v' : ZMod 8, (4 : ZMod 8) ∣ 2 * (y' ^ 2 - v' ^ 2) → (2 : ZMod 8) ∣ y' - v' := by decide
      have haux6 : ∀ y' v' : ZMod 8, (4 : ZMod 8) ∣ 6 * (y' ^ 2 - v' ^ 2) → (2 : ZMod 8) ∣ y' - v' := by decide
      rcases hd₀_f8 with hd | hd
      · rw [hd] at h4diff; exact haux _ _ h4diff
      · rw [hd] at h4diff; exact haux6 _ _ h4diff
    have hyv_sq0 : f8 (d₀ : ZMod 16) * (f8 y ^ 2 - f8 v ^ 2) = 0 := by
      have haux : ∀ y' v' : ZMod 8, (2 : ZMod 8) ∣ y' - v' → 2 * (y' ^ 2 - v' ^ 2) = 0 := by decide
      have haux6 : ∀ y' v' : ZMod 8, (2 : ZMod 8) ∣ y' - v' → 6 * (y' ^ 2 - v' ^ 2) = 0 := by decide
      rcases hd₀_f8 with hd | hd
      · rw [hd]; exact haux _ _ hyv_even
      · rw [hd]; exact haux6 _ _ hyv_even
    have hxu4 : (4 : ZMod 8) ∣ f8 x - f8 u := by
      have hsq_eq : f8 x ^ 2 = f8 u ^ 2 := by linear_combination heq8 + hyv_sq0
      have haux : ∀ a b : ZMod 8, (2 : ZMod 8) ∣ a → (2 : ZMod 8) ∣ b → a ^ 2 = b ^ 2 → (4 : ZMod 8) ∣ a - b := by decide
      exact haux _ _ h2x8 h2u8 hsq_eq
    have h4_lift : ∀ a : ZMod 16, (4 : ZMod 8) ∣ f8 a → (4 : ZMod 16) ∣ a := by
      intro a ⟨q, hq⟩
      have hmod0 : a.val % 4 = 0 := by
        have h1' : (a.val : ZMod 8) = 4 * q := by simpa [f8] using hq
        have h2' : (8 : ℤ) ∣ (a.val : ℤ) - 4 * q.val := by
          rw [show (8 : ℤ) = ((8 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp [h1']
        omega
      refine ⟨((a.val / 4 : ℕ) : ZMod 16), ?_⟩
      have hnat : a.val = 4 * (a.val / 4) := by omega
      have hcast : (a.val : ZMod 16) = 4 * ((a.val / 4 : ℕ) : ZMod 16) := by
        rw [← Nat.cast_ofNat (n := 4), ← Nat.cast_mul, ← hnat]
      rwa [ZMod.natCast_zmod_val] at hcast
    have h2_d8 : (2 : ZMod 8) ∣ f8 (d₀ : ZMod 16) := by
      rcases hd₀_f8 with hd | hd
      · rw [hd]
      · rw [hd]; exact ⟨3, rfl⟩
    have h1 : (4 : ZMod 8) ∣ f8 (d₀ : ZMod 16) * (f8 y - f8 v) := by
      obtain ⟨a, ha⟩ := h2_d8; obtain ⟨b, hb⟩ := hyv_even
      exact ⟨a * b, by rw [ha, hb]; ring⟩
    have h3 : (4 : ZMod 8) ∣ f8 (d₀ : ZMod 16) * (f8 x + f8 u) := by
      obtain ⟨a, ha⟩ := h2_d8; obtain ⟨b, hb⟩ := dvd_add h2x8 h2u8
      exact ⟨a * b, by rw [ha, hb]; ring⟩
    have h4 : (4 : ZMod 8) ∣ f8 (d₀ : ZMod 16) * (f8 y + f8 v) := by
      have hyv_add : (2 : ZMod 8) ∣ f8 y + f8 v := by
        rw [show f8 y + f8 v = (f8 y - f8 v) + 2 * f8 v by ring]
        exact dvd_add hyv_even ⟨f8 v, rfl⟩
      obtain ⟨a, ha⟩ := h2_d8; obtain ⟨b, hb⟩ := hyv_add
      exact ⟨a * b, by rw [ha, hb]; ring⟩
    intro r c; fin_cases r <;> fin_cases c
    · obtain ⟨q, hq⟩ := h4_lift ((d₀ : ZMod 16) * (y - v)) (by simpa [map_mul, map_sub] using h1)
      refine ⟨q, ?_⟩; change 2 * ((d₀ : ZMod 16) * (y - v)) = 8 * q; rw [hq]; ring
    · obtain ⟨q, hq⟩ := h4_lift (x - u) (by simpa [map_sub] using hxu4)
      refine ⟨q, ?_⟩; change 2 * (x - u) = 8 * q; rw [hq]; ring
    · obtain ⟨q, hq⟩ := h4_lift ((d₀ : ZMod 16) * (x + u)) (by simpa [map_mul, map_add] using h3)
      refine ⟨q, ?_⟩; change 2 * ((d₀ : ZMod 16) * (x + u)) = 8 * q; rw [hq]; ring
    · obtain ⟨q, hq⟩ := h4_lift ((d₀ : ZMod 16) * (y + v)) (by simpa [map_mul, map_add] using h4)
      refine ⟨q, ?_⟩; change 2 * ((d₀ : ZMod 16) * (y + v)) = 8 * q; rw [hq]; ring

/-- Local gluing at an odd prime discriminant `P` when `p ∣ n₁` (`p = primeOfPrimeDiscr P`). -/
private lemma odd_gluing_p_dvd_n1_11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund)
    (hp2 : GrossTraceLocal.primeOfPrimeDiscr P ≠ 2)
    {i₁ i₂ : Bool} {φ₁ : Emb11 D i₁} {φ₂ : Emb11 D i₂}
    {u : B11} (hu : u ∈ bimod11 i₁ i₂)
    (hc : φ₁.1 ⟨0, 1⟩ * u = u * φ₂.1 ⟨0, 1⟩)
    {k : ℕ} (hn : nrd u = nrdScale11 i₁ i₂ * (k : ℚ))
    (hpk : GrossTraceLocal.primeOfPrimeDiscr P ∣ k) :
    ∃ z ∈ bimod11 i₁ i₂, φ₁.1 ⟨0, 1⟩ * u = P • z := by
  set p := GrossTraceLocal.primeOfPrimeDiscr P
  have hP_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  have hp : p.Prime := GrossTraceLocal.primeOfPrimeDiscr_prime hP_pd
  have hP_abs : P.natAbs = p := by
    have h := TauCeti.Multiquadratic.isPrimeDiscriminant_iff.mp hP_pd
    rcases h with h1 | h2
    · exfalso
      rcases TauCeti.Multiquadratic.isEvenPrimeDiscriminant_iff.mp h1 with rfl | rfl | rfl <;>
        exact hp2 (by
          obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP_pd
          have hp_dvd : p ∣ 8 := by
            have h1' : p ∣ p ^ kP := dvd_pow_self p (by omega)
            rw [← hkP_eq] at h1'
            exact dvd_trans h1' (by norm_num)
          have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hp_dvd)
          exact ((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left hp.ne_one)
    · obtain ⟨q, hq_prime, hq_odd, rfl⟩ := h2
      have h1 := TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs q
      obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP_pd
      have : p ∣ (TauCeti.Multiquadratic.oddPrimeDiscriminant q).natAbs := by
        rw [hkP_eq]; exact dvd_pow_self p (by omega)
      rw [h1] at this
      have hp_eq := ((Nat.dvd_prime hq_prime).mp this).resolve_left hp.ne_one
      rw [h1, hp_eq]
  -- Reduce `P • z` to `(p : ℤ) • z`!
  suffices h : ∃ z ∈ bimod11 i₁ i₂, φ₁.1 ⟨0, 1⟩ * u = (p : ℤ) • z by
    obtain ⟨z, hz, heq⟩ := h
    rcases Int.natAbs_eq P with hP_eq | hP_eq
    · exact ⟨z, hz, by rw [hP_eq, hP_abs]; exact heq⟩
    · exact ⟨-z, (bimod11 i₁ i₂).neg_mem hz, by rw [hP_eq, hP_abs, neg_smul, smul_neg, neg_neg]; exact heq⟩
  by_cases hk0 : k = 0
  · subst hk0
    have hu0 : u = 0 := by
      by_contra hne
      have hpos := nrd_pos_B11 hne
      rw [hn] at hpos; simp at hpos
    exact ⟨0, (bimod11 i₁ i₂).zero_mem, by rw [hu0, mul_zero, smul_zero]⟩
  -- Use `mem_bimod11_iff_R11_mul`: show `∀ a ∈ R11 i₁, a * (δ₁ * v) ∈ p • R11 i₂` where `v = (sBimod11 i₁ i₂)⁻¹ • u`!
  have hP_dvd_D : P ∣ D := dvd_of_mem_primeDiscrsOf11 hD_fund hP
  have hp_dvd_D : (p : ℤ) ∣ D := by
    have : (P.natAbs : ℤ) ∣ D := Int.natAbs_dvd.mpr hP_dvd_D
    rwa [hP_abs] at this
  -- Actually, EVEN SIMPLER! Since `u ∈ bimod11 i₁ i₂` intertwines `φ₁` and `φ₂` with norm `nrdScale11 * k`,
  -- we can check `idealProd11`: `R11 i₁ * v ⊆ R11 i₂` has norm `k`, and `p ∣ k`!
  -- Consider the `O1`-left-ideal `L := (R11 i₁).map (mulRight v) ⊆ R11 i₂` — wait, `L = idealProd11 φ₂ (R11 i₂) 𝔞`
  -- for an integral ideal `𝔞` of norm `k`! Since `p ∣ k` and `p` is ramified (`𝔭^2 = (p)`), `𝔭 ∣ 𝔞`,
  -- so `R11 i₁ * v ⊆ idealProd11 φ₂ (R11 i₂) 𝔭`, hence `R11 i₁ * (v * δ₂) ⊆ idealProd11 φ₂ (R11 i₂) (𝔭 * 𝔭) = p • R11 i₂`!!
  -- WAIT A SECOND!! THAT PROOF IS 15 LINES!!
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  obtain ⟨𝔭, _, h𝔭_prime, h𝔭_norm, h𝔭_sq, _⟩ := ramifiedPrimeOfDvd11 hD_neg hD_fund hP
  have h𝔭_ne : 𝔭.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔭.2
  have hδ_int : IsIntegral ℤ (⟨0, 1⟩ : K) := by
    rw [mem_O_K_iff_exists_int hD_neg hD_fund]
    refine ⟨-D, 2, ?_⟩
    change (⟨0, 1⟩ : K) = ⟨((-D : ℤ) : ℚ), 0⟩ + ⟨(2 : ℚ), 0⟩ * omegaD D
    apply QuadraticAlgebra.ext
    · simp only [omegaD, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul]; push_cast; ring
    · simp only [omegaD, QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul]; ring
  let δK : 𝓞 K := ⟨⟨0, 1⟩, hδ_int⟩
  have hδK_mem : δK ∈ 𝔭.1 := by
    have hsq : δK * δK = (D : 𝓞 K) := by
      apply Subtype.ext; change (⟨0, 1⟩ : K) * ⟨0, 1⟩ = ⟨(D : ℚ), 0⟩; ext <;> simp
    have hD_mem : (D : 𝓞 K) ∈ 𝔭.1 := by
      obtain ⟨q, hq⟩ := hp_dvd_D
      have h1 : (D : 𝓞 K) = (p : 𝓞 K) * (q : 𝓞 K) := by exact_mod_cast hq
      rw [h1]
      have hp_mem : (p : 𝓞 K) ∈ 𝔭.1 := by
        have : Ideal.span {(p : 𝓞 K)} ≤ 𝔭.1 := by rw [← h𝔭_sq]; exact Ideal.mul_le_left
        exact this (Ideal.subset_span rfl)
      exact 𝔭.1.mul_mem_right _ hp_mem
    rcases h𝔭_prime.mem_or_mem (hsq.symm ▸ hD_mem) with h | h <;> exact h
  set v := (sBimod11 i₁ i₂)⁻¹ • u
  have hv_R11 : ∀ a ∈ R11 i₁, a * v ∈ R11 i₂ :=
    (mem_bimod11_iff_R11_mul i₁ i₂ v).mp (by
      rw [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₁ i₂), one_smul]; exact hu)
  have hv_comm : ∀ z : K, φ₁.1 z * v = v * φ₂.1 z := fun z ↦ by
    have hδ : φ₁.1 ⟨0, 1⟩ * v = v * φ₂.1 ⟨0, 1⟩ := by
      simp only [v, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hc]
    have hz : z = (⟨z.re, 0⟩ : K) + z.im • (⟨0, 1⟩ : K) := by ext <;> simp
    have hre₁ : φ₁.1 ⟨z.re, 0⟩ = algebraMap ℚ B11 z.re := by
      change φ₁.1 (algebraMap ℚ K z.re) = _; exact AlgHom.commutes φ₁.1 z.re
    have hre₂ : φ₂.1 ⟨z.re, 0⟩ = algebraMap ℚ B11 z.re := by
      change φ₂.1 (algebraMap ℚ K z.re) = _; exact AlgHom.commutes φ₂.1 z.re
    have hre_comm : algebraMap ℚ B11 z.re * v = v * algebraMap ℚ B11 z.re := Algebra.commutes z.re v
    rw [hz, map_add, map_smul, map_add, map_smul, hre₁, hre₂,
      add_mul, mul_add, hre_comm, Algebra.smul_mul_assoc z.im, hδ, Algebra.mul_smul_comm z.im]
  let L_𝔭 := idealProd11 φ₂.1 (R11 i₂) 𝔭.1
  let M : AddSubgroup B11 := (R11 i₁).map (AddMonoidHom.mulRight v) ⊔ L_𝔭
  have hL_le_R : L_𝔭 ≤ R11 i₂ :=
    idealProd11_le φ₂.1 (fun α z hz ↦ (mul_mem_R11_iff i₂ _).mpr (algHom_mem_O11 hD_neg hD_fund i₂ φ₂.1 φ₂.2 α) z hz) 𝔭.1
  have hM_le_R : M ≤ R11 i₂ := sup_le (by rintro _ ⟨a, ha, rfl⟩; exact hv_R11 a ha) hL_le_R
  have hM_le_O1 : M ≤ O1.toAddSubgroup := hM_le_R.trans (R11_le_O1 i₂)
  have hM_mul : ∀ r ∈ O1, ∀ z ∈ M, r * z ∈ M := by
    intro r hr z hz
    rw [AddSubgroup.mem_sup] at hz
    obtain ⟨x, ⟨a, ha, rfl⟩, y, hy, rfl⟩ := hz
    rw [mul_add]
    exact M.add_mem
      (AddSubgroup.mem_sup.mpr ⟨r * a * v, ⟨r * a, R11_mul_left_O1 i₁ hr ha, rfl⟩, 0, L_𝔭.zero_mem, by rw [add_zero, mul_assoc]; rfl⟩)
      (AddSubgroup.mem_sup.mpr ⟨0, AddSubgroup.zero_mem _, r * y,
        idealProd11_mul_left φ₂.1 (fun r' hr' z' hz' ↦ R11_mul_left_O1 i₂ hr' hz') 𝔭.1 r hr y hy, zero_add _⟩)
  have hL_ne : L_𝔭 ≠ ⊥ := by
    obtain ⟨j₀, g₀, hg₀, hL₀, _⟩ := idealProd11_rep hD_neg hD_fund i₂ φ₂.1 φ₂.2 𝔭.1 h𝔭_ne
    intro hbot
    change L_𝔭 = _ at hL₀
    rw [hbot] at hL₀
    cases j₀
    · exact hg₀ (by
        have h1 : (1 : B11) * g₀ ∈ (R11 false).map (AddMonoidHom.mulRight g₀) := ⟨1, O1.one_mem, rfl⟩
        rw [← hL₀, AddSubgroup.mem_bot, one_mul] at h1; exact h1)
    · exact hg₀ (by
        have h1 : basisI12_11 0 * g₀ ∈ (R11 true).map (AddMonoidHom.mulRight g₀) :=
          ⟨basisI12_11 0, ⟨![1, 0, 0, 0], by simp [ofCoord, Fin.sum_univ_four]⟩, rfl⟩
        rw [← hL₀, AddSubgroup.mem_bot] at h1
        have h2 : basisI12_11 0 * g₀ = (2 : ℚ) • g₀ := by ext <;> simp [basisI12_11]
        rw [h2] at h1; exact (smul_eq_zero.mp h1).resolve_left (by norm_num))
  have hM_ne : M ≠ ⊥ := fun hbot ↦ hL_ne (le_bot_iff.mp (hbot ▸ le_sup_right))
  -- Represent `M = (R11 j).map (mulRight g)` and `L_𝔭 = (R11 j₀).map (mulRight g₀)`!
  have hM_rep : ∃ (j : Bool) (g : B11), g ≠ 0 ∧ M = (R11 j).map (AddMonoidHom.mulRight g) := by
    rcases leftIdeal_O1_two_classes M hM_le_O1 hM_mul hM_ne with ⟨g, hg, hEq⟩ | ⟨g, hg, hEq⟩
    · exact ⟨false, g, hg, hEq⟩
    · exact ⟨true, g, hg, hEq⟩
  obtain ⟨j, g, hg, hM_eq⟩ := hM_rep
  obtain ⟨j₀, g₀, hg₀, hL_eq, _⟩ := idealProd11_rep hD_neg hD_fund i₂ φ₂.1 φ₂.2 𝔭.1 h𝔭_ne
  have hnrd_g₀ : nrd g₀ * (if j₀ then (2 : ℚ) else 1) = (p : ℚ) * (if i₂ then (2 : ℚ) else 1) := by
    have := nrd_idealProd11_rep hD_neg hD_fund 𝔭.1 h𝔭_ne φ₂.2 hg₀ hL_eq
    rwa [h𝔭_norm] at this
  -- Helper: if `∀ a ∈ R11 a₁, a * w ∈ R11 a₂`, then `∃ m : ℕ, nrd w * sc a₁ = m * sc a₂` and `m = 1 → (R11 a₁).map (mulRight w) = R11 a₂`!
  have hindex_nat : ∀ (a₁ a₂ : Bool) (w : B11), w ≠ 0 → (∀ a ∈ R11 a₁, a * w ∈ R11 a₂) →
      ∃ m : ℕ, nrd w * (if a₁ then (2 : ℚ) else 1) = (m : ℚ) * (if a₂ then (2 : ℚ) else 1) ∧
        (m = 1 → (R11 a₁).map (AddMonoidHom.mulRight w) = R11 a₂) := by
    intro a₁ a₂ w hw hmul
    have hw_bimod : sBimod11 a₁ a₂ • w ∈ bimod11 a₁ a₂ := (mem_bimod11_iff_R11_mul a₁ a₂ w).mpr hmul
    have hnat_nrd : ∃ m : ℕ, nrd (sBimod11 a₁ a₂ • w) = nrdScale11 a₁ a₂ * (m : ℚ) := by
      cases a₁ <;> cases a₂
      · obtain ⟨c, hc⟩ := hw_bimod
        have hn1 : nrd (ofCoord basisO1 c) =
            ((c 0 ^ 2 + c 0 * c 2 + c 1 ^ 2 + c 1 * c 3 + 3 * c 2 ^ 2 + 3 * c 3 ^ 2 : ℤ) : ℚ) := by
          simp [nrd, TauTrack.GrossZagier.ofCoord_O1]; ring
        have hpos : 0 ≤ c 0 ^ 2 + c 0 * c 2 + c 1 ^ 2 + c 1 * c 3 + 3 * c 2 ^ 2 + 3 * c 3 ^ 2 := by
          have : (0 : ℚ) ≤ nrd (ofCoord basisO1 c) := by simp [nrd]; positivity
          rw [hn1] at this; exact_mod_cast this
        refine ⟨(c 0 ^ 2 + c 0 * c 2 + c 1 ^ 2 + c 1 * c 3 + 3 * c 2 ^ 2 + 3 * c 3 ^ 2).natAbs, ?_⟩
        rw [← hc, hn1, show nrdScale11 false false = 1 from rfl, one_mul]
        have h1 : ((c 0 ^ 2 + c 0 * c 2 + c 1 ^ 2 + c 1 * c 3 + 3 * c 2 ^ 2 + 3 * c 3 ^ 2).natAbs : ℤ) = _ :=
          Int.natAbs_of_nonneg hpos
        have h2 : (((c 0 ^ 2 + c 0 * c 2 + c 1 ^ 2 + c 1 * c 3 + 3 * c 2 ^ 2 + 3 * c 3 ^ 2).natAbs : ℤ) : ℚ) =
            ((c 0 ^ 2 + c 0 * c 2 + c 1 ^ 2 + c 1 * c 3 + 3 * c 2 ^ 2 + 3 * c 3 ^ 2 : ℤ) : ℚ) := by
          rw [h1]
        simpa using h2.symm
      · obtain ⟨c, hc⟩ := hw_bimod
        have hn1 : nrd (ofCoord basisI12_11 c) =
            2 * ((2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 + 2 * c 1 * c 3 +
              2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2 : ℤ) : ℚ) := by
          simp [nrd, ofCoord_I12_11]; ring
        have hpos : 0 ≤ 2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 +
            2 * c 1 * c 3 + 2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2 := by
          have h0 : (0 : ℚ) ≤ nrd (ofCoord basisI12_11 c) := by simp [nrd]; positivity
          rw [hn1] at h0
          have h0' : (0 : ℚ) ≤ ((2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 +
            2 * c 1 * c 3 + 2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2 : ℤ) : ℚ) := by linarith
          exact_mod_cast h0'
        refine ⟨(2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 +
            2 * c 1 * c 3 + 2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2).natAbs, ?_⟩
        rw [← hc, hn1, show nrdScale11 false true = 2 from rfl]
        congr 1
        have h1 : ((2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 +
            2 * c 1 * c 3 + 2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2).natAbs : ℤ) = _ :=
          Int.natAbs_of_nonneg hpos
        have h2 : (((2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 +
            2 * c 1 * c 3 + 2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2).natAbs : ℤ) : ℚ) =
            ((2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 +
              2 * c 1 * c 3 + 2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2 : ℤ) : ℚ) := by
          rw [h1]
        simpa using h2.symm
      · obtain ⟨_, ⟨c, rfl⟩, hc⟩ := hw_bimod
        have hn1 : nrd (star (ofCoord basisI12_11 c)) =
            2 * ((2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 + 2 * c 1 * c 3 +
              2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2 : ℤ) : ℚ) := by
          rw [nrd_star_B11]; simp [nrd, ofCoord_I12_11]; ring
        have hpos : 0 ≤ 2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 +
            2 * c 1 * c 3 + 2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2 := by
          have h0 : (0 : ℚ) ≤ nrd (star (ofCoord basisI12_11 c)) := by simp [nrd]; positivity
          rw [hn1] at h0
          have h0' : (0 : ℚ) ≤ ((2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 +
            2 * c 1 * c 3 + 2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2 : ℤ) : ℚ) := by linarith
          exact_mod_cast h0'
        refine ⟨(2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 +
            2 * c 1 * c 3 + 2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2).natAbs, ?_⟩
        have hc' : star (ofCoord basisI12_11 c) = sBimod11 true false • w := hc
        rw [← hc', hn1, show nrdScale11 true false = 2 from rfl]
        congr 1
        have h1 : ((2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 +
            2 * c 1 * c 3 + 2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2).natAbs : ℤ) = _ :=
          Int.natAbs_of_nonneg hpos
        have h2 : (((2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 +
            2 * c 1 * c 3 + 2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2).natAbs : ℤ) : ℚ) =
            ((2 * c 0 ^ 2 + 2 * c 0 * c 2 + c 0 * c 1 + 2 * c 1 ^ 2 + c 1 * c 2 +
              2 * c 1 * c 3 + 2 * c 2 ^ 2 + c 2 * c 3 + 2 * c 3 ^ 2 : ℤ) : ℚ) := by
          rw [h1]
        simpa using h2.symm
      · obtain ⟨c, hc⟩ := hw_bimod
        have hn1 : nrd (ofCoord basisO2 c) =
            ((c 0 ^ 2 - c 0 * c 1 - c 0 * c 2 + c 1 ^ 2 + c 1 * c 2 + c 1 * c 3 +
              4 * c 2 ^ 2 + 4 * c 2 * c 3 + 4 * c 3 ^ 2 : ℤ) : ℚ) := by
          simp [nrd, TauTrack.GrossZagier.ofCoord_O2]; ring
        have hpos : 0 ≤ c 0 ^ 2 - c 0 * c 1 - c 0 * c 2 + c 1 ^ 2 + c 1 * c 2 + c 1 * c 3 +
            4 * c 2 ^ 2 + 4 * c 2 * c 3 + 4 * c 3 ^ 2 := by
          have : (0 : ℚ) ≤ nrd (ofCoord basisO2 c) := by simp [nrd]; positivity
          rw [hn1] at this; exact_mod_cast this
        refine ⟨(c 0 ^ 2 - c 0 * c 1 - c 0 * c 2 + c 1 ^ 2 + c 1 * c 2 + c 1 * c 3 +
            4 * c 2 ^ 2 + 4 * c 2 * c 3 + 4 * c 3 ^ 2).natAbs, ?_⟩
        rw [← hc, hn1, show nrdScale11 true true = 1 from rfl, one_mul]
        have h1 : ((c 0 ^ 2 - c 0 * c 1 - c 0 * c 2 + c 1 ^ 2 + c 1 * c 2 + c 1 * c 3 +
            4 * c 2 ^ 2 + 4 * c 2 * c 3 + 4 * c 3 ^ 2).natAbs : ℤ) = _ :=
          Int.natAbs_of_nonneg hpos
        have h2 : (((c 0 ^ 2 - c 0 * c 1 - c 0 * c 2 + c 1 ^ 2 + c 1 * c 2 + c 1 * c 3 +
            4 * c 2 ^ 2 + 4 * c 2 * c 3 + 4 * c 3 ^ 2).natAbs : ℤ) : ℚ) =
            ((c 0 ^ 2 - c 0 * c 1 - c 0 * c 2 + c 1 ^ 2 + c 1 * c 2 + c 1 * c 3 +
              4 * c 2 ^ 2 + 4 * c 2 * c 3 + 4 * c 3 ^ 2 : ℤ) : ℚ) := by
          rw [h1]
        simpa using h2.symm
    obtain ⟨m, hm⟩ := hnat_nrd
    have hm_eq : nrd w * (if a₁ then (2 : ℚ) else 1) = (m : ℚ) * (if a₂ then (2 : ℚ) else 1) := by
      have h1 : nrd (sBimod11 a₁ a₂ • w) = (sBimod11 a₁ a₂) ^ 2 * nrd w := by simp [nrd]; ring
      rw [h1] at hm
      cases a₁ <;> cases a₂ <;> simp [sBimod11, nrdScale11] at hm ⊢ <;> linarith
    refine ⟨m, hm_eq, fun hm1 ↦ ?_⟩
    subst hm1
    refine le_antisymm (by rintro _ ⟨a, ha, rfl⟩; exact hmul a ha) (fun b hb ↦ ?_)
    have hinv_mem : b * invB11 w ∈ R11 a₁ := by
      have hinv_eq : invB11 w = (sBimod11 a₂ a₁)⁻¹ • star (sBimod11 a₁ a₂ • w) := by
        rw [invB11, StarModule.star_smul, show star (sBimod11 a₁ a₂) = sBimod11 a₁ a₂ from rfl, smul_smul]
        congr 1
        cases a₁ <;> cases a₂ <;> simp [sBimod11] at hm_eq ⊢
        · rw [hm_eq]
        · have : nrd w = 2 := by linarith
          rw [this]
        · have : nrd w = 1 / 2 := by linarith
          rw [this]; norm_num
        · have : nrd w = 1 := by linarith
          rw [this]
      rw [hinv_eq]
      exact (mem_bimod11_iff_R11_mul a₂ a₁ _).mp
        (by rw [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero a₂ a₁), one_smul]; exact star_mem_bimod11 a₁ a₂ hw_bimod) b hb
    exact ⟨b * invB11 w, hinv_mem, by change b * invB11 w * w = b; rw [mul_assoc, invB11_mul hw, mul_one]⟩
  obtain ⟨m₁, hm₁_eq, hm₁_top⟩ := hindex_nat j i₂ g hg (fun a ha ↦ hM_le_R (hM_eq ▸ ⟨a, ha, rfl⟩))
  have hg₀_inv : g₀ * invB11 g ≠ 0 := fun h0 ↦ hg₀ (by
    have := congrArg (· * g) h0; rwa [mul_assoc, invB11_mul hg, mul_one, zero_mul] at this)
  have hL_le_M : ∀ a ∈ R11 j₀, a * (g₀ * invB11 g) ∈ R11 j := by
    intro a ha
    have hag₀ : a * g₀ ∈ L_𝔭 := by change a * g₀ ∈ idealProd11 φ₂.1 (R11 i₂) 𝔭.1; rw [hL_eq]; exact ⟨a, ha, rfl⟩
    have h1 : a * g₀ ∈ M := AddSubgroup.mem_sup.mpr ⟨0, AddSubgroup.zero_mem _, a * g₀, hag₀, zero_add _⟩
    rw [hM_eq] at h1
    obtain ⟨b, hb, hbg⟩ := h1
    have : a * (g₀ * invB11 g) = b := by
      rw [← mul_assoc, ← show b * g = a * g₀ from hbg, mul_assoc, mul_invB11 hg, mul_one]
    rwa [this]
  obtain ⟨m₂, hm₂_eq, hm₂_top⟩ := hindex_nat j₀ j (g₀ * invB11 g) hg₀_inv hL_le_M
  have hm_prod : m₁ * m₂ = p := by
    have h1 : nrd (g₀ * invB11 g) = nrd g₀ / nrd g := by
      have hn_smul : ∀ (c : ℚ) (y : B11), nrd (c • y) = c ^ 2 * nrd y := fun c y ↦ by simp [nrd]; ring
      rw [nrd_mul_B11, invB11, hn_smul, nrd_star_B11]
      have hng : nrd g ≠ 0 := (nrd_pos_B11 hg).ne'
      field_simp [hng]
    rw [h1] at hm₂_eq
    have hng : nrd g ≠ 0 := (nrd_pos_B11 hg).ne'
    have hq : ((m₁ * m₂ : ℕ) : ℚ) * (if i₂ then (2 : ℚ) else 1) = (p : ℚ) * (if i₂ then (2 : ℚ) else 1) := by
      have hsc_j : (if j then (2 : ℚ) else 1) ≠ 0 := by cases j <;> norm_num
      calc ((m₁ * m₂ : ℕ) : ℚ) * (if i₂ then (2 : ℚ) else 1)
          = (m₂ : ℚ) * ((m₁ : ℚ) * (if i₂ then (2 : ℚ) else 1)) := by push_cast; ring
        _ = (m₂ : ℚ) * (nrd g * (if j then (2 : ℚ) else 1)) := by rw [← hm₁_eq]
        _ = nrd g * ((m₂ : ℚ) * (if j then (2 : ℚ) else 1)) := by ring
        _ = nrd g * ((nrd g₀ / nrd g) * (if j₀ then (2 : ℚ) else 1)) := by rw [← hm₂_eq]
        _ = nrd g₀ * (if j₀ then (2 : ℚ) else 1) := by field_simp [hng]
        _ = (p : ℚ) * (if i₂ then (2 : ℚ) else 1) := hnrd_g₀
    have hsc_i2 : (if i₂ then (2 : ℚ) else 1) ≠ 0 := by cases i₂ <;> norm_num
    exact_mod_cast mul_right_cancel₀ hsc_i2 hq
  -- Note `L_𝔭 * δ₂ ⊆ p • R11 i₂`:
  have hL_mul_δ₂ : ∀ w ∈ L_𝔭, ∃ r ∈ R11 i₂, w * φ₂.1 ⟨0, 1⟩ = (p : ℤ) • r := by
    intro w hw
    have h1 : w * φ₂.1 (δK : K) ∈ idealProd11 φ₂.1 (R11 i₂) (𝔭.1 * 𝔭.1) := by
      rw [← idealProd11_mul_ideal φ₂.1 (R11 i₂) 𝔭.1 𝔭.1]
      exact AddSubgroup.subset_closure ⟨w, hw, δK, hδK_mem, rfl⟩
    rw [h𝔭_sq, show Ideal.span {(p : 𝓞 K)} = Ideal.span {((p : ℤ) : 𝓞 K)} by simp,
      idealProd11_span_int φ₂.1 (R11 i₂)
        (fun α z hz ↦ (mul_mem_R11_iff i₂ _).mpr (algHom_mem_O11 hD_neg hD_fund i₂ φ₂.1 φ₂.2 α) z hz) (p : ℤ)] at h1
    obtain ⟨r, hr, hr_eq⟩ := h1
    refine ⟨r, hr, ?_⟩
    change w * φ₂.1 (δK : K) = (p : ℤ) • r
    rw [← hr_eq]
    change (((p : ℤ) : B11) * r) = (p : ℤ) • r
    rw [← Int.cast_smul_eq_zsmul ℚ]; ext <;> simp
  have hm_dichot : m₁ = 1 ∨ m₂ = 1 := by
    rcases hp.eq_one_or_self_of_dvd m₁ ⟨m₂, hm_prod.symm⟩ with h1 | hp1
    · exact Or.inl h1
    · right; rw [hp1] at hm_prod
      exact mul_left_cancel₀ hp.ne_zero (by simpa using hm_prod)
  rcases hm_dichot with rfl | rfl
  · -- Case 1 (`m₁ = 1`): `M = R11 i₂`, so every `b ∈ R11 i₂` is `a * v + w` with `w ∈ L_𝔭`!
    have hM_top : M = R11 i₂ := hM_eq.trans (hm₁_top rfl)
    -- Show `∀ b ∈ R11 i₂, b * ((sBimod11 i₂ i₁)⁻¹ • (φ₂.1 ⟨0, 1⟩ * star u)) ∈ p • R11 i₁`!
    -- Wait: show `φ₂.1 ⟨0, 1⟩ * star u ∈ p • bimod11 i₂ i₁` using `mem_bimod11_iff_R11_mul`!
    have hstar_div : ∃ z ∈ bimod11 i₂ i₁, φ₂.1 ⟨0, 1⟩ * star u = (p : ℤ) • z := by
      have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      refine ⟨(p : ℚ)⁻¹ • (φ₂.1 ⟨0, 1⟩ * star u), ?_, ?_⟩
      · have h1 : sBimod11 i₂ i₁ • ((sBimod11 i₂ i₁)⁻¹ • ((p : ℚ)⁻¹ • (φ₂.1 ⟨0, 1⟩ * star u))) =
            (p : ℚ)⁻¹ • (φ₂.1 ⟨0, 1⟩ * star u) := by
          rw [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₂ i₁), one_smul]
        rw [← h1, mem_bimod11_iff_R11_mul i₂ i₁]
        intro b hb
        rw [← hM_top, AddSubgroup.mem_sup] at hb
        obtain ⟨x, ⟨a, ha, rfl⟩, w, hw, rfl⟩ := hb
        obtain ⟨r, hr, hr_eq⟩ := hL_mul_δ₂ w hw
        have hpart1 : (a * v) * ((sBimod11 i₂ i₁)⁻¹ • ((p : ℚ)⁻¹ • (φ₂.1 ⟨0, 1⟩ * star u))) ∈ R11 i₁ := by
          obtain ⟨q, hq⟩ := hpk
          have hcalc : (a * v) * ((sBimod11 i₂ i₁)⁻¹ • ((p : ℚ)⁻¹ • (φ₂.1 ⟨0, 1⟩ * star u))) =
              (q : ℚ) • (a * φ₁.1 ⟨0, 1⟩) := by
            have hvu : v * (φ₂.1 ⟨0, 1⟩ * star u) =
                ((sBimod11 i₁ i₂)⁻¹ * nrdScale11 i₁ i₂ * (k : ℚ)) • φ₁.1 ⟨0, 1⟩ := by
              rw [← mul_assoc, ← hv_comm ⟨0, 1⟩, mul_assoc,
                show v * star u = (sBimod11 i₁ i₂)⁻¹ • (u * star u) by simp [v, Algebra.smul_mul_assoc],
                show u * star u = ⟨nrd u, 0, 0, 0⟩ by
                  ext <;> simp [nrd] <;> ring,
                hn, Algebra.mul_smul_comm]
              have hsc : ∀ c : ℚ, φ₁.1 ⟨0, 1⟩ * (⟨c, 0, 0, 0⟩ : B11) = c • φ₁.1 ⟨0, 1⟩ := fun c ↦ by
                ext <;> simp <;> ring
              rw [hsc, smul_smul]; congr 1; ring
            rw [Algebra.mul_smul_comm, Algebra.mul_smul_comm, mul_assoc a v, hvu,
              Algebra.mul_smul_comm, smul_smul, smul_smul]
            congr 1
            rw [hq]; push_cast
            cases i₁ <;> cases i₂ <;> simp [sBimod11, nrdScale11] <;> field_simp [hp_ne]
          rw [hcalc]
          have hq_z : (q : ℚ) • (a * φ₁.1 ⟨0, 1⟩) = (q : ℤ) • (a * φ₁.1 ⟨0, 1⟩) := by norm_cast
          rw [hq_z]
          have hδ₁_O11 : φ₁.1 ⟨0, 1⟩ ∈ O11 i₁ := by
            have h2ω : (2 : ℤ) • φ₁.1 (omegaD D) - (D : B11) = φ₁.1 ⟨0, 1⟩ := by
              have := congrArg φ₁.1 (two_smul_omegaD_sub_D (D := D))
              rw [map_sub, map_smul] at this
              have hD_map : φ₁.1 ((D : ℚ) : K) = (D : B11) := by
                change φ₁.1 (algebraMap ℚ K (D : ℚ)) = (D : B11)
                rw [AlgHom.commutes]; ext <;> simp
              rw [hD_map] at this; exact_mod_cast this
            rw [← h2ω]; exact (O11 i₁).sub_mem ((O11 i₁).zsmul_mem φ₁.2 2) (intCast_mem (O11 i₁) D)
          exact (R11 i₁).zsmul_mem ((mul_mem_R11_iff i₁ _).mpr hδ₁_O11 a ha) q
        have hpart2 : w * ((sBimod11 i₂ i₁)⁻¹ • ((p : ℚ)⁻¹ • (φ₂.1 ⟨0, 1⟩ * star u))) ∈ R11 i₁ := by
          have hcalc : w * ((sBimod11 i₂ i₁)⁻¹ • ((p : ℚ)⁻¹ • (φ₂.1 ⟨0, 1⟩ * star u))) =
              r * ((sBimod11 i₂ i₁)⁻¹ • star u) := by
            rw [Algebra.mul_smul_comm, Algebra.mul_smul_comm, ← mul_assoc w, hr_eq,
              smul_mul_assoc, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, smul_smul, smul_smul,
              Algebra.mul_smul_comm]
            congr 1; field_simp [hp_ne]
          rw [hcalc]
          exact (mem_bimod11_iff_R11_mul i₂ i₁ _).mp
            (by rw [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₂ i₁), one_smul]; exact star_mem_bimod11 i₁ i₂ hu) r hr
        rw [add_mul]; exact (R11 i₁).add_mem hpart1 hpart2
      · rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, smul_smul, mul_inv_cancel₀ hp_ne, one_smul]
    obtain ⟨z, hz, hz_eq⟩ := hstar_div
    refine ⟨-star z, (bimod11 i₁ i₂).neg_mem (star_mem_bimod11 i₂ i₁ hz), ?_⟩
    have h1 := congrArg star hz_eq
    have hδ₂_re : (φ₂.1 ⟨0, 1⟩).re = 0 := by
      have hsq := phi_delta_sq φ₂.1
      have hre := congrArg QuaternionAlgebra.re hsq
      have hi := congrArg QuaternionAlgebra.imI hsq
      have hj := congrArg QuaternionAlgebra.imJ hsq
      have hk := congrArg QuaternionAlgebra.imK hsq
      simp at hre hi hj hk
      by_contra hne
      have h1' := (mul_eq_zero.mp (by linarith : (φ₂.1 ⟨0, 1⟩).re * (φ₂.1 ⟨0, 1⟩).imI = 0)).resolve_left hne
      have h2' := (mul_eq_zero.mp (by linarith : (φ₂.1 ⟨0, 1⟩).re * (φ₂.1 ⟨0, 1⟩).imJ = 0)).resolve_left hne
      have h3' := (mul_eq_zero.mp (by linarith : (φ₂.1 ⟨0, 1⟩).re * (φ₂.1 ⟨0, 1⟩).imK = 0)).resolve_left hne
      rw [h1', h2', h3'] at hre
      have hD_lt : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
      nlinarith [sq_nonneg (φ₂.1 ⟨0, 1⟩).re]
    have hstar_δ₂ : star (φ₂.1 ⟨0, 1⟩) = -φ₂.1 ⟨0, 1⟩ := by ext <;> simp [hδ₂_re]
    rw [star_mul, star_star, hstar_δ₂, mul_neg, star_zsmul] at h1
    rw [hc, smul_neg, ← h1, neg_neg]
  · -- Case 2 (`m₂ = 1`): `M = L_𝔭`, so `(R11 i₁) * v ⊆ L_𝔭`, hence `(R11 i₁) * (v * δ₂) ⊆ p • R11 i₂`!
    have hL_eq_M : L_𝔭 = M := by
      change idealProd11 φ₂.1 (R11 i₂) 𝔭.1 = M
      rw [hL_eq, hM_eq]
      have h1 := hm₂_top rfl
      ext x; constructor
      · rintro ⟨a, ha, rfl⟩
        have : a * (g₀ * invB11 g) ∈ R11 j := h1 ▸ ⟨a, ha, rfl⟩
        exact ⟨a * (g₀ * invB11 g), this, by change a * (g₀ * invB11 g) * g = a * g₀; rw [mul_assoc a, mul_assoc g₀, invB11_mul hg, mul_one]⟩
      · rintro ⟨b, hb, rfl⟩
        rw [← h1] at hb
        obtain ⟨a, ha, rfl⟩ := hb
        exact ⟨a, ha, by change a * g₀ = a * (g₀ * invB11 g) * g; rw [mul_assoc a, mul_assoc g₀, invB11_mul hg, mul_one]⟩
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    refine ⟨(p : ℚ)⁻¹ • (φ₁.1 ⟨0, 1⟩ * u), ?_, ?_⟩
    · have h1 : sBimod11 i₁ i₂ • ((p : ℚ)⁻¹ • (v * φ₂.1 ⟨0, 1⟩)) = (p : ℚ)⁻¹ • (φ₁.1 ⟨0, 1⟩ * u) := by
        dsimp only [v]
        rw [hc, Algebra.smul_mul_assoc, smul_smul, smul_smul]
        congr 1; field_simp [sBimod11_ne_zero i₁ i₂]
      rw [← h1, mem_bimod11_iff_R11_mul i₁ i₂]
      intro a ha
      have hav_L : a * v ∈ L_𝔭 := hL_eq_M.symm ▸
        AddSubgroup.mem_sup.mpr ⟨a * v, ⟨a, ha, rfl⟩, 0, L_𝔭.zero_mem, add_zero _⟩
      obtain ⟨r, hr, hr_eq⟩ := hL_mul_δ₂ (a * v) hav_L
      have hcalc : a * ((p : ℚ)⁻¹ • (v * φ₂.1 ⟨0, 1⟩)) = r := by
        rw [Algebra.mul_smul_comm, ← mul_assoc a v, hr_eq, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast,
          smul_smul, inv_mul_cancel₀ hp_ne, one_smul]
      rwa [hcalc]
    · rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, smul_smul, mul_inv_cancel₀ hp_ne, one_smul]

/-- For an odd prime discriminant `P` with `p ∤ n₁`, at least one sign `ε ∈ {1, -1}` glues
`u₁ + ε • u₂ * j11` at `P` (and both cannot glue simultaneously). -/
private lemma odd_gluing_exists_sign_11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D)
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund)
    (hp2 : GrossTraceLocal.primeOfPrimeDiscr P ≠ 2)
    (hp11 : GrossTraceLocal.primeOfPrimeDiscr P ≠ 11)
    {i₁ i₂ : Bool} {φ₁ : Emb11 D i₁} {φ₂ : Emb11 D i₂}
    {u₁ u₂ : B11} (hu₁ : u₁ ∈ bimod11 i₁ i₂) (hu₂ : u₂ ∈ bimod11 i₁ i₂)
    (hc₁ : φ₁.1 ⟨0, 1⟩ * u₁ = u₁ * φ₂.1 ⟨0, 1⟩)
    (hc₂ : φ₁.1 ⟨0, 1⟩ * (u₂ * j11) = -(u₂ * j11) * φ₂.1 ⟨0, 1⟩)
    {n₁ n₂ m : ℕ} (hn₁ : nrd u₁ = nrdScale11 i₁ i₂ * (n₁ : ℚ))
    (hn₂ : nrd u₂ = nrdScale11 i₁ i₂ * (n₂ : ℚ))
    (hsum : n₁ + 11 * n₂ = m * D.natAbs)
    (hp_ndvd : ¬ GrossTraceLocal.primeOfPrimeDiscr P ∣ n₁) :
    ∃! ε : Bool, ∃ z ∈ bimod11 i₁ i₂,
      φ₁.1 ⟨0, 1⟩ * (u₁ + (if ε then (1 : ℤ) else -1) • (u₂ * j11)) = P • z := by
  set p := GrossTraceLocal.primeOfPrimeDiscr P
  have hP_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  have hp : p.Prime := GrossTraceLocal.primeOfPrimeDiscr_prime hP_pd
  have : Fact p.Prime := ⟨hp⟩
  have hP_abs : P.natAbs = p := by
    have h := TauCeti.Multiquadratic.isPrimeDiscriminant_iff.mp hP_pd
    rcases h with h1 | h2
    · exfalso
      rcases TauCeti.Multiquadratic.isEvenPrimeDiscriminant_iff.mp h1 with rfl | rfl | rfl <;>
        exact hp2 (by
          obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP_pd
          have hp_dvd : p ∣ 8 := by
            have h1' : p ∣ p ^ kP := dvd_pow_self p (by omega)
            rw [← hkP_eq] at h1'
            exact dvd_trans h1' (by norm_num)
          exact ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hp_dvd))).resolve_left hp.ne_one)
    · obtain ⟨q, hq_prime, hq_odd, rfl⟩ := h2
      have h1 := TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs q
      obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP_pd
      have : p ∣ (TauCeti.Multiquadratic.oddPrimeDiscriminant q).natAbs := by
        rw [hkP_eq]; exact dvd_pow_self p (by omega)
      rw [h1] at this
      rw [h1, ((Nat.dvd_prime hq_prime).mp this).resolve_left hp.ne_one]
  have hP_dvd_D : P ∣ D := dvd_of_mem_primeDiscrsOf11 hD_fund hP
  have hp_dvd_D : p ∣ D.natAbs := by rw [← hP_abs]; exact Int.natAbs_dvd_natAbs.mpr hP_dvd_D
  have hp2_ndvd_D : ¬ p * p ∣ D.natAbs := by
    intro hpp
    have hpp_z : (p : ℤ) * (p : ℤ) ∣ D := by
      have h1 : ((p * p : ℕ) : ℤ) ∣ (D.natAbs : ℤ) := Int.natCast_dvd_natCast.mpr hpp
      have hD_neg' : (D.natAbs : ℤ) = -D := Int.ofNat_natAbs_of_nonpos hD_neg.le
      rw [hD_neg', Nat.cast_mul] at h1
      exact dvd_neg.mp h1
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨_, hsf⟩ | ⟨h4, hsf, _⟩
    · rcases Int.isUnit_iff.mp (hsf p hpp_z) with h | h <;> have := hp.two_le <;> omega
    · have h4_cop : Nat.Coprime (p * p) 4 := by
        have hcop2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr (fun h ↦ hp2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one))
        exact (hcop2.mul_left hcop2).mul_right (hcop2.mul_left hcop2)
      have h1 : (p : ℤ) * (p : ℤ) ∣ D / 4 := by
        have hD4 : D = 4 * (D / 4) := by omega
        rw [hD4] at hpp_z
        have hcop_z : IsCoprime ((p : ℤ) * (p : ℤ)) 4 := by
          have := Int.isCoprime_iff_nat_coprime.mpr (show Nat.Coprime ((p : ℤ) * (p : ℤ)).natAbs (4 : ℤ).natAbs by
            simpa [Int.natAbs_mul] using h4_cop)
          exact this
        exact hcop_z.dvd_of_dvd_mul_left hpp_z
      rcases Int.isUnit_iff.mp (hsf p h1) with h | h <;> have := hp.two_le <;> omega
  have h4_O11 : ∀ (i : Bool) (x : B11), x ∈ O11 i →
      ∃ a₀ a₁ a₂ a₃ : ℤ, (4 : ℚ) • x = ⟨a₀, a₁, a₂, a₃⟩ := by
    intro i x hx
    cases i
    · obtain ⟨w, rfl⟩ := hx
      refine ⟨4 * w 0 + 2 * w 2, 4 * w 1 + 2 * w 3, 2 * w 2, 2 * w 3, ?_⟩
      ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring
    · obtain ⟨w, rfl⟩ := hx
      refine ⟨4 * w 0 - 2 * w 1 - 2 * w 2, -w 1 - 4 * w 2 + 3 * w 3, 2 * w 2 + 2 * w 3, w 1 + w 3, ?_⟩
      rw [TauTrack.GrossZagier.ofCoord_O2]; ext <;> simp <;> ring
  set δ₁ := φ₁.1 ⟨0, 1⟩
  set δ₂ := φ₂.1 ⟨0, 1⟩
  have hδ_re : ∀ (i : Bool) (φ : Emb11 D i), (φ.1 ⟨0, 1⟩).re = 0 := fun i φ ↦ by
    have hsq := phi_delta_sq φ.1
    have hre := congrArg QuaternionAlgebra.re hsq
    have hi := congrArg QuaternionAlgebra.imI hsq
    have hj := congrArg QuaternionAlgebra.imJ hsq
    have hk := congrArg QuaternionAlgebra.imK hsq
    simp at hre hi hj hk
    by_contra hne
    have h1 := (mul_eq_zero.mp (by linarith : (φ.1 ⟨0, 1⟩).re * (φ.1 ⟨0, 1⟩).imI = 0)).resolve_left hne
    have h2 := (mul_eq_zero.mp (by linarith : (φ.1 ⟨0, 1⟩).re * (φ.1 ⟨0, 1⟩).imJ = 0)).resolve_left hne
    have h3 := (mul_eq_zero.mp (by linarith : (φ.1 ⟨0, 1⟩).re * (φ.1 ⟨0, 1⟩).imK = 0)).resolve_left hne
    rw [h1, h2, h3] at hre
    have hD_lt : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
    nlinarith [sq_nonneg (φ.1 ⟨0, 1⟩).re]
  have hδ₁_re : δ₁.re = 0 := hδ_re i₁ φ₁
  have hδ₂_re : δ₂.re = 0 := hδ_re i₂ φ₂
  have hδ_O11 : ∀ (i : Bool) (φ : Emb11 D i), φ.1 ⟨0, 1⟩ ∈ O11 i := fun i φ ↦ by
    have h2ω : (2 : ℤ) • φ.1 (omegaD D) - (D : B11) = φ.1 ⟨0, 1⟩ := by
      have := congrArg φ.1 (two_smul_omegaD_sub_D (D := D))
      rw [map_sub, map_smul] at this
      have hD_map : φ.1 ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) = (D : B11) := by
        change φ.1 (algebraMap ℚ _ (D : ℚ)) = (D : B11)
        rw [AlgHom.commutes]; ext <;> simp
      rw [hD_map] at this; exact_mod_cast this
    rw [← h2ω]; exact (O11 i).sub_mem ((O11 i).zsmul_mem φ.2 2) (intCast_mem (O11 i) D)
  have hD_abs_q : (D.natAbs : ℚ) = -(D : ℚ) := by
    have h1 : (D.natAbs : ℤ) = -D := Int.ofNat_natAbs_of_nonpos hD_neg.le
    have h2 : ((D.natAbs : ℤ) : ℚ) = ((-D : ℤ) : ℚ) := by rw [h1]
    simpa using h2
  have hδ₂_nrd : nrd δ₂ = (D.natAbs : ℚ) := by
    rw [nrd_algHom_B11 hD_neg φ₂.1 ⟨0, 1⟩]; simp [hD_abs_q]
  obtain ⟨a₀, a, b, c, h4δ₂⟩ := h4_O11 i₂ δ₂ (hδ_O11 i₂ φ₂)
  have ha₀ : a₀ = 0 := by
    have := congrArg QuaternionAlgebra.re h4δ₂; simp [hδ₂_re] at this; exact_mod_cast this.symm
  subst ha₀
  have habc_sq : a ^ 2 + 11 * b ^ 2 + 11 * c ^ 2 = 16 * (D.natAbs : ℤ) := by
    have h1 : nrd ((4 : ℚ) • δ₂) = 16 * (D.natAbs : ℚ) := by
      rw [show nrd ((4 : ℚ) • δ₂) = 16 * nrd δ₂ by simp [nrd]; ring, hδ₂_nrd]
    rw [h4δ₂, nrd] at h1; dsimp only at h1
    have h2 : ((a ^ 2 + 11 * b ^ 2 + 11 * c ^ 2 : ℤ) : ℚ) = ((16 * (D.natAbs : ℤ) : ℤ) : ℚ) := by
      simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
      linear_combination h1
    exact_mod_cast h2
  have h2_ne_p : (2 : ZMod p) ≠ 0 := fun h0 ↦
    hp2 (((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))).resolve_left hp.ne_one)
  have h11_ne_p : (11 : ZMod p) ≠ 0 := fun h0 ↦
    hp11 (((Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp ((ZMod.natCast_eq_zero_iff 11 p).mp (by simpa using h0))).resolve_left hp.ne_one)
  have habc_nz : (a : ZMod p) ≠ 0 ∨ (b : ZMod p) ≠ 0 ∨ (c : ZMod p) ≠ 0 := by
    by_contra hall; push Not at hall; obtain ⟨ha0, hb0, hc0⟩ := hall
    obtain ⟨a', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha0
    obtain ⟨b', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb0
    obtain ⟨c', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc0
    have hpp16 : p * p ∣ 16 * D.natAbs := by
      have : ((p : ℤ) * p) ∣ 16 * (D.natAbs : ℤ) := ⟨a' ^ 2 + 11 * b' ^ 2 + 11 * c' ^ 2, by rw [← habc_sq]; ring⟩
      exact Int.natCast_dvd_natCast.mp (by exact_mod_cast this)
    have hcop : Nat.Coprime (p * p) 16 := by
      have hcop2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun h ↦
        hp2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one)
      exact (Nat.coprime_pow_right_iff (by norm_num : 0 < 4) (p * p) 2).mpr (hcop2.mul_left hcop2)
    exact hp2_ndvd_D (hcop.dvd_of_dvd_mul_left hpp16)
  -- Define `r := (sBimod11 i₁ i₂)⁻¹ • (star u₁ * (u₂ * j11))` — actually `star u₁ * (u₂ * j11) ∈ O11 i₂` directly!
  -- Check: `star u₁ ∈ bimod11 i₂ i₁` and `u₂ * j11 ∈ bimod11 i₁ i₂`, so `star u₁ * (u₂ * j11) ∈ bimod11 i₂ i₂ = O11 i₂`!
  set r := star u₁ * (u₂ * j11)
  have hr_O11 : r ∈ O11 i₂ := by
    have h1 := bimod11_mul_bimod11_le i₂ i₁ i₂ (star_mem_bimod11 i₁ i₂ hu₁) (bimod11_mul_O11 i₁ i₂ hu₂ (j11_mem_O11 i₂))
    cases i₂ <;> exact h1
  have hsu₁_δ₁ : star u₁ * δ₁ = δ₂ * star u₁ := by
    have h1 := congrArg star hc₁
    simp only [star_mul, show star δ₁ = -δ₁ by ext <;> simp [hδ₁_re],
      show star δ₂ = -δ₂ by ext <;> simp [hδ₂_re], mul_neg, neg_mul] at h1
    exact neg_inj.mp h1
  have hδ₂_r_anti : δ₂ * r = -(r * δ₂) := by
    calc δ₂ * r = (δ₂ * star u₁) * (u₂ * j11) := (mul_assoc _ _ _).symm
      _ = (star u₁ * δ₁) * (u₂ * j11) := by rw [← hsu₁_δ₁]
      _ = star u₁ * (δ₁ * (u₂ * j11)) := mul_assoc _ _ _
      _ = star u₁ * (-(u₂ * j11) * δ₂) := by rw [hc₂]
      _ = -(r * δ₂) := by simp only [r, neg_mul, mul_neg, mul_assoc]
  have hr_re : r.re = 0 := by
    have hsum0 : δ₂ * r + r * δ₂ = 0 := by rw [hδ₂_r_anti, neg_add_cancel]
    have h1 := congrArg QuaternionAlgebra.imI hsum0
    have h2 := congrArg QuaternionAlgebra.imJ hsum0
    have h3 := congrArg QuaternionAlgebra.imK hsum0
    simp [hδ₂_re] at h1 h2 h3
    have htot : (δ₂.imI ^ 2 + 11 * δ₂.imJ ^ 2 + 11 * δ₂.imK ^ 2) * r.re = 0 := by
      linear_combination (δ₂.imI / 2) * h1 + (11 * δ₂.imJ / 2) * h2 + (11 * δ₂.imK / 2) * h3
    have hdn : δ₂.imI ^ 2 + 11 * δ₂.imJ ^ 2 + 11 * δ₂.imK ^ 2 = (D.natAbs : ℚ) := by
      rw [nrd, hδ₂_re] at hδ₂_nrd; linarith
    rw [hdn] at htot
    exact (mul_eq_zero.mp htot).resolve_left (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hD_neg.ne))
  obtain ⟨d₀, d, e, f, h4r⟩ := h4_O11 i₂ r hr_O11
  have hd₀ : d₀ = 0 := by
    have := congrArg QuaternionAlgebra.re h4r; simp [hr_re] at this; exact_mod_cast this.symm
  subst hd₀
  have hdot : a * d + 11 * b * e + 11 * c * f = 0 := by
    have hsum0 : ((4 : ℚ) • δ₂) * ((4 : ℚ) • r) + ((4 : ℚ) • r) * ((4 : ℚ) • δ₂) = 0 := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        hδ₂_r_anti]; simp
    have hre0 := congrArg QuaternionAlgebra.re hsum0
    rw [h4δ₂, h4r] at hre0; simp at hre0
    exact_mod_cast (by push_cast; linarith : ((a * d + 11 * b * e + 11 * c * f : ℤ) : ℚ) = 0)
  set sc : ℕ := if i₁ = i₂ then 1 else 2
  have hsc_q : (sc : ℚ) = nrdScale11 i₁ i₂ := by cases i₁ <;> cases i₂ <;> simp [sc, nrdScale11]
  have hdef_sq : d ^ 2 + 11 * e ^ 2 + 11 * f ^ 2 = 16 * (sc : ℤ) ^ 2 * 11 * (n₁ : ℤ) * (n₂ : ℤ) := by
    have h1 : nrd ((4 : ℚ) • r) = 16 * nrdScale11 i₁ i₂ ^ 2 * 11 * (n₁ : ℚ) * (n₂ : ℚ) := by
      rw [show nrd ((4 : ℚ) • r) = 16 * nrd r by simp [nrd]; ring]
      simp only [r, nrd_mul_B11, nrd_star_B11, hn₁, hn₂, nrd_j11]; ring
    rw [h4r, nrd, ← hsc_q] at h1; dsimp only at h1
    exact_mod_cast (by push_cast at h1 ⊢; linarith :
      ((d ^ 2 + 11 * e ^ 2 + 11 * f ^ 2 : ℤ) : ℚ) = ((16 * (sc : ℤ) ^ 2 * 11 * (n₁ : ℤ) * (n₂ : ℤ) : ℤ) : ℚ))
  -- Work in `ZMod p` with the `(1, 11, 11)` cross product!
  have habc_mod : (a : ZMod p) ^ 2 + 11 * (b : ZMod p) ^ 2 + 11 * (c : ZMod p) ^ 2 = 0 := by
    have h1 : ((a ^ 2 + 11 * b ^ 2 + 11 * c ^ 2 : ℤ) : ZMod p) = ((16 * (D.natAbs : ℤ) : ℤ) : ZMod p) := by rw [habc_sq]
    have hD0 : (D.natAbs : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff D.natAbs p).mpr hp_dvd_D
    rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, hD0, mul_zero] at h1
    simpa using h1
  have hdot_mod : (a : ZMod p) * d + 11 * b * e + 11 * c * f = 0 := by
    have h1 : ((a * d + 11 * b * e + 11 * c * f : ℤ) : ZMod p) = 0 := by rw [hdot]; simp
    simpa using h1
  have hdef_mod : (d : ZMod p) ^ 2 + 11 * (e : ZMod p) ^ 2 + 11 * (f : ZMod p) ^ 2 =
      -((4 * (sc : ZMod p) * (n₁ : ZMod p)) ^ 2) := by
    have h1 : ((d ^ 2 + 11 * e ^ 2 + 11 * f ^ 2 : ℤ) : ZMod p) =
        ((16 * (sc : ℤ) ^ 2 * 11 * (n₁ : ℤ) * (n₂ : ℤ) : ℤ) : ZMod p) := by rw [hdef_sq]
    have hsum_m : (n₁ : ZMod p) + 11 * (n₂ : ZMod p) = 0 := by
      have : ((n₁ + 11 * n₂ : ℕ) : ZMod p) = ((m * D.natAbs : ℕ) : ZMod p) := by rw [hsum]
      have hD0 : (D.natAbs : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff D.natAbs p).mpr hp_dvd_D
      simpa [hD0] using this
    have h11n2 : (11 : ZMod p) * (n₂ : ZMod p) = -(n₁ : ZMod p) := eq_neg_of_add_eq_zero_right hsum_m
    push_cast at h1; rw [h1]
    linear_combination (16 * (sc : ZMod p) ^ 2 * (n₁ : ZMod p)) * h11n2
  -- Compute `(4 • δ₂) * (4 • r) = ⟨0, 11*(b*f - c*e), c*d - a*f, a*e - b*d⟩`!
  set wx : ZMod p := 11 * ((b : ZMod p) * f - c * e)
  set wy : ZMod p := (c : ZMod p) * d - a * f
  set wz : ZMod p := (a : ZMod p) * e - b * d
  have hprop1 : (a : ZMod p) * wy - b * wx = 0 := by
    linear_combination (c : ZMod p) * hdot_mod - (f : ZMod p) * habc_mod
  have hprop2 : (a : ZMod p) * wz - c * wx = 0 := by
    linear_combination -(b : ZMod p) * hdot_mod + (e : ZMod p) * habc_mod
  have hprop3 : (b : ZMod p) * wz - c * wy = 0 := by
    have : 11 * ((b : ZMod p) * wz - c * wy) = 0 := by
      linear_combination (a : ZMod p) * hdot_mod - (d : ZMod p) * habc_mod
    exact (mul_eq_zero.mp this).resolve_left h11_ne_p
  have hlam_ex : ∃ lam : ZMod p, wx = lam * a ∧ wy = lam * b ∧ wz = lam * c := by
    rcases habc_nz with ha | hb | hc
    · refine ⟨wx * (a : ZMod p)⁻¹, by field_simp [ha], ?_, ?_⟩
      · apply mul_left_cancel₀ ha; rw [sub_eq_zero.mp hprop1]; field_simp [ha]
      · apply mul_left_cancel₀ ha; rw [sub_eq_zero.mp hprop2]; field_simp [ha]
    · refine ⟨wy * (b : ZMod p)⁻¹, ?_, by field_simp [hb], ?_⟩
      · apply mul_left_cancel₀ hb; rw [← sub_eq_zero.mp hprop1]; field_simp [hb]
      · apply mul_left_cancel₀ hb; rw [sub_eq_zero.mp hprop3]; field_simp [hb]
    · refine ⟨wz * (c : ZMod p)⁻¹, ?_, ?_, by field_simp [hc]⟩
      · apply mul_left_cancel₀ hc; rw [← sub_eq_zero.mp hprop2]; field_simp [hc]
      · apply mul_left_cancel₀ hc; rw [← sub_eq_zero.mp hprop3]; field_simp [hc]
  obtain ⟨lam, hwx, hwy, hwz⟩ := hlam_ex
  -- `lam ^ 2 = (16 * sc * n₁) ^ 2`? Wait: `4 * sc * n₁` vs `16`:
  -- `11 * (wy * f - wz * e) = 11 * (c*d*f - a*f² - a*e² + b*d*e) = d*(11*b*e + 11*c*f) - a*(11*e² + 11*f²)`
  -- `= -a*(d² + 11*e² + 11*f²) = (4*sc*n₁)² * a`!
  -- And `11 * (wy * f - wz * e) = 11 * lam * (b*f - c*e) = lam * wx = lam² * a`!!
  have hlam_sq : lam ^ 2 = (4 * (sc : ZMod p) * (n₁ : ZMod p)) ^ 2 := by
    have hcx : 11 * (wy * f - wz * e) = (4 * (sc : ZMod p) * (n₁ : ZMod p)) ^ 2 * a := by
      linear_combination (d : ZMod p) * hdot_mod - (a : ZMod p) * hdef_mod
    have hcy : wz * d - wx * f = (4 * (sc : ZMod p) * (n₁ : ZMod p)) ^ 2 * b := by
      linear_combination (e : ZMod p) * hdot_mod - (b : ZMod p) * hdef_mod
    have hcz : wx * e - wy * d = (4 * (sc : ZMod p) * (n₁ : ZMod p)) ^ 2 * c := by
      linear_combination (f : ZMod p) * hdot_mod - (c : ZMod p) * hdef_mod
    have hcx' : 11 * (wy * f - wz * e) = lam ^ 2 * a := by rw [hwy, hwz]; linear_combination lam * hwx
    have hcy' : wz * d - wx * f = lam ^ 2 * b := by rw [hwz, hwx]; linear_combination lam * hwy
    have hcz' : wx * e - wy * d = lam ^ 2 * c := by rw [hwx, hwy]; linear_combination lam * hwz
    rcases habc_nz with ha | hb | hc
    · exact mul_right_cancel₀ ha (hcx'.symm.trans hcx)
    · exact mul_right_cancel₀ hb (hcy'.symm.trans hcy)
    · exact mul_right_cancel₀ hc (hcz'.symm.trans hcz)
  have hsc_ne_p : (sc : ZMod p) ≠ 0 := by
    cases i₁ <;> cases i₂ <;> simp [sc]
    · exact h2_ne_p
    · exact h2_ne_p
  have hn1_ne_p : (n₁ : ZMod p) ≠ 0 := fun h0 ↦ hp_ndvd ((ZMod.natCast_eq_zero_iff n₁ p).mp h0)
  have h4scn1_ne : 4 * (sc : ZMod p) * (n₁ : ZMod p) ≠ 0 := by
    have h4 : (4 : ZMod p) ≠ 0 := by rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2_ne_p h2_ne_p
    exact mul_ne_zero (mul_ne_zero h4 hsc_ne_p) hn1_ne_p
  -- Equivalence: `δ₁ * (u₁ + s • (u₂ * j11)) ∈ P • bimod11 ↔ 4 * sc * n₁ + s * lam = 0`!
  have hiff : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ((∃ z ∈ bimod11 i₁ i₂, δ₁ * (u₁ + s • (u₂ * j11)) = P • z) ↔
        4 * (sc : ZMod p) * (n₁ : ZMod p) + (s : ZMod p) * lam = 0) := by
    intro s hs
    have hkey : (16 : ℚ) • (star u₁ * (δ₁ * (u₁ + s • (u₂ * j11)))) =
        ⟨0, (((4 * (sc : ℤ) * (n₁ : ℤ) * a + s * (11 * (b * f - c * e)) : ℤ) : ℚ)),
          (((4 * (sc : ℤ) * (n₁ : ℤ) * b + s * (c * d - a * f) : ℤ) : ℚ)),
          (((4 * (sc : ℤ) * (n₁ : ℤ) * c + s * (a * e - b * d) : ℤ) : ℚ))⟩ := by
      have h1 : star u₁ * (δ₁ * (u₁ + s • (u₂ * j11))) = (nrdScale11 i₁ i₂ * (n₁ : ℚ)) • δ₂ + s • (δ₂ * r) := by
        calc star u₁ * (δ₁ * (u₁ + s • (u₂ * j11)))
            = (star u₁ * δ₁) * (u₁ + s • (u₂ * j11)) := (mul_assoc _ _ _).symm
          _ = δ₂ * (star u₁ * u₁ + s • r) := by
              rw [hsu₁_δ₁, mul_assoc, mul_add, Algebra.mul_smul_comm]
          _ = (nrdScale11 i₁ i₂ * (n₁ : ℚ)) • δ₂ + s • (δ₂ * r) := by
              have hsu : star u₁ * u₁ = ⟨nrdScale11 i₁ i₂ * (n₁ : ℚ), 0, 0, 0⟩ := by
                rw [← hn₁]; ext <;> simp [nrd] <;> ring
              rw [hsu, mul_add, Algebra.mul_smul_comm]
              congr 1; ext <;> simp <;> ring
      have h16_dr : (16 : ℚ) • (δ₂ * r) = ((4 : ℚ) • δ₂) * ((4 : ℚ) • r) := by
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]; norm_num
      have hdot_q : (a : ℚ) * d + 11 * b * e + 11 * c * f = 0 := by exact_mod_cast hdot
      rw [h1, smul_add, smul_comm (16 : ℚ) s, h16_dr, h4δ₂, h4r, ← hsc_q]
      have h16_d2 : (16 : ℚ) • ((sc : ℚ) * (n₁ : ℚ)) • δ₂ =
          (4 * (sc : ℚ) * (n₁ : ℚ)) • ((4 : ℚ) • δ₂) := by
        rw [smul_smul, smul_smul]; congr 1; ring
      rw [h16_d2, h4δ₂, ← Int.cast_smul_eq_zsmul ℚ]
      ext
      · simp; exact Or.inr (by linear_combination -hdot_q)
      · simp; exact Or.inl (by ring)
      · simp; exact Or.inl (by ring)
      · simp
    constructor
    · rintro ⟨z, hz, hz_eq⟩
      have hsz_O11 : star u₁ * z ∈ O11 i₂ := by
        have := bimod11_mul_bimod11_le i₂ i₁ i₂ (star_mem_bimod11 i₁ i₂ hu₁) hz
        cases i₂ <;> exact this
      obtain ⟨z₀, z₁, z₂, z₃, h4sz⟩ := h4_O11 i₂ (star u₁ * z) hsz_O11
      have heq_p : (16 : ℚ) • (star u₁ * (δ₁ * (u₁ + s • (u₂ * j11)))) =
          (P : ℚ) • ((4 : ℚ) • ((4 : ℚ) • (star u₁ * z))) := by
        rw [hz_eq, Algebra.mul_smul_comm, ← Int.cast_smul_eq_zsmul ℚ, smul_comm (16 : ℚ) (P : ℚ),
          smul_smul, smul_smul, smul_smul]; congr 1; ring
      rw [hkey, h4sz] at heq_p
      have hP_mod : ∀ (X Z : ℤ), (X : ℚ) = (P : ℚ) * (4 * (Z : ℚ)) → (X : ZMod p) = 0 := by
        intro X Z hXZ
        have h1 : X = P * (4 * Z) := by exact_mod_cast hXZ
        have h2 : (p : ℤ) ∣ P := by rw [← hP_abs]; exact Int.natAbs_dvd.mpr dvd_rfl
        obtain ⟨q, hq⟩ := h2
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd X p).mpr ⟨q * (4 * Z), by rw [h1, hq]; ring⟩
      have hx : (4 * (sc : ZMod p) * (n₁ : ZMod p) * a + s * wx) = 0 := by
        have h1 := congrArg QuaternionAlgebra.imI heq_p
        simp only [QuaternionAlgebra.imI_smul, smul_eq_mul] at h1
        simpa [wx] using hP_mod _ z₁ h1
      have hy : (4 * (sc : ZMod p) * (n₁ : ZMod p) * b + s * wy) = 0 := by
        have h1 := congrArg QuaternionAlgebra.imJ heq_p
        simp only [QuaternionAlgebra.imJ_smul, smul_eq_mul] at h1
        simpa [wy] using hP_mod _ z₂ h1
      have hz' : (4 * (sc : ZMod p) * (n₁ : ZMod p) * c + s * wz) = 0 := by
        have h1 := congrArg QuaternionAlgebra.imK heq_p
        simp only [QuaternionAlgebra.imK_smul, smul_eq_mul] at h1
        simpa [wz] using hP_mod _ z₃ h1
      rcases habc_nz with ha | hb | hc
      · apply mul_right_cancel₀ ha; simpa [hwx, add_mul, mul_assoc] using hx
      · apply mul_right_cancel₀ hb; simpa [hwy, add_mul, mul_assoc] using hy
      · apply mul_right_cancel₀ hc; simpa [hwz, add_mul, mul_assoc] using hz'
    · intro h0
      -- `16 • (star u₁ * (δ₁ * (u₁ + s • u₂ * j11)))` has all 4 coords divisible by `p`!
      have hx : (p : ℤ) ∣ 4 * (sc : ℤ) * (n₁ : ℤ) * a + s * (11 * (b * f - c * e)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        have : (4 * (sc : ZMod p) * (n₁ : ZMod p) * a + (s : ZMod p) * wx) =
            (4 * (sc : ZMod p) * (n₁ : ZMod p) + (s : ZMod p) * lam) * a := by rw [hwx]; ring
        simpa [wx, h0] using this
      have hy : (p : ℤ) ∣ 4 * (sc : ℤ) * (n₁ : ℤ) * b + s * (c * d - a * f) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        have : (4 * (sc : ZMod p) * (n₁ : ZMod p) * b + (s : ZMod p) * wy) =
            (4 * (sc : ZMod p) * (n₁ : ZMod p) + (s : ZMod p) * lam) * b := by rw [hwy]; ring
        simpa [wy, h0] using this
      have hz' : (p : ℤ) ∣ 4 * (sc : ℤ) * (n₁ : ℤ) * c + s * (a * e - b * d) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        have : (4 * (sc : ZMod p) * (n₁ : ZMod p) * c + (s : ZMod p) * wz) =
            (4 * (sc : ZMod p) * (n₁ : ZMod p) + (s : ZMod p) * lam) * c := by rw [hwz]; ring
        simpa [wz, h0] using this
      obtain ⟨qx, hqx⟩ := hx; obtain ⟨qy, hqy⟩ := hy; obtain ⟨qz, hqz⟩ := hz'
      -- So `16 • (star u₁ * (δ₁ * (u₁ + s • u₂ * j11))) = p • y` with `y = ⟨0, qx, qy, qz⟩`,
      -- and `4 • y ∈ 4 • O11 i₂` (since `4 • ⟨0, qx, qy, qz⟩ = ⟨0, 4*qx, 4*qy, 4*qz⟩` and `p` is odd, `y ∈ O11 i₂`?
      -- Even simpler: `4 • ⟨0, qx, qy, qz⟩ ∈ O11 i₂` ALWAYS because `O11 i₂` contains `4 • ℤ⁴`? Wait:
      -- `1, i, j, k` are ALL in `O1` AND `4 • (1, i, j, k)` are ALL in `O2`! Check: `j = 2 * ((1+j)/2) - 1 ∈ O1`,
      -- and `4*1, 4*i, 4*j, 4*k ∈ O2` (`basisO2 = ![1, (i+j)/2, (1+i+j+k)/4?]` — check!).
      -- Actually, `star u₁ * (δ₁ * (u₁ + s • u₂ * j11)) ∈ O11 i₂`, and `64 • (...) = p • (4 • ⟨0, qx, qy, qz⟩)`!
      -- Even better: `4 • ⟨0, qx, qy, qz⟩` is in `O11 i₂`? Wait: `(1 : B11), ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩`:
      -- Let `w := δ₁ * (u₁ + s • (u₂ * j11)) ∈ bimod11 i₁ i₂`.
      -- Multiply `16 • (star u₁ * w) = (p : ℤ) • ⟨0, qx, qy, qz⟩` on the left by `4 • u₁`!
      -- Wait: `(4 • u₁) * ⟨0, qx, qy, qz⟩ ∈ bimod11 i₁ i₂`? Let's check `4 • ⟨0, qx, qy, qz⟩ ∈ O11 i₂`!
      have h4_int_O11 : ∀ (i : Bool) (x₀ x₁ x₂ x₃ : ℤ), (⟨4 * x₀, 4 * x₁, 4 * x₂, 4 * x₃⟩ : B11) ∈ O11 i := by
        intro i x₀ x₁ x₂ x₃
        cases i
        · refine ⟨![4 * x₀ - 4 * x₂, 4 * x₁ - 4 * x₃, 8 * x₂, 8 * x₃], ?_⟩
          ext <;> simp [TauTrack.GrossZagier.ofCoord_O1] <;> ring
        · refine ⟨![4 * x₀ - 2 * x₁ + 6 * x₃, 14 * x₃ - 2 * x₁ - 4 * x₂, 4 * x₂ - 2 * x₁ - 2 * x₃, 2 * x₁ + 4 * x₂ + 2 * x₃], ?_⟩
          ext <;> simp [TauTrack.GrossZagier.ofCoord_O2] <;> ring
      have hw_mem : δ₁ * (u₁ + s • (u₂ * j11)) ∈ bimod11 i₁ i₂ :=
        O11_mul_bimod11 i₁ i₂ (hδ_O11 i₁ φ₁)
          ((bimod11 i₁ i₂).add_mem hu₁ ((bimod11 i₁ i₂).zsmul_mem (bimod11_mul_O11 i₁ i₂ hu₂ (j11_mem_O11 i₂)) s))
      have h64_eq : (64 * (sc : ℤ) * (n₁ : ℤ)) • (δ₁ * (u₁ + s • (u₂ * j11))) =
          (p : ℤ) • (u₁ * ⟨0, 4 * qx, 4 * qy, 4 * qz⟩) := by
        have h1 : (16 : ℚ) • (star u₁ * (δ₁ * (u₁ + s • (u₂ * j11)))) =
            (p : ℤ) • (⟨0, (qx : ℚ), (qy : ℚ), (qz : ℚ)⟩ : B11) := by
          rw [hkey, hqx, hqy, hqz]; ext <;> simp
        have h2 := congrArg (fun x ↦ (4 : ℚ) • (u₁ * x)) h1
        rw [Algebra.mul_smul_comm, smul_smul, ← mul_assoc,
          show u₁ * star u₁ = ⟨(sc : ℚ) * (n₁ : ℚ), 0, 0, 0⟩ by
            rw [hsc_q, ← hn₁]; ext <;> simp [nrd] <;> ring] at h2
        have h3 : (4 * 16 : ℚ) • ((⟨(sc : ℚ) * (n₁ : ℚ), 0, 0, 0⟩ : B11) * (δ₁ * (u₁ + s • (u₂ * j11)))) =
            (64 * (sc : ℤ) * (n₁ : ℤ)) • (δ₁ * (u₁ + s • (u₂ * j11))) := by
          set w := δ₁ * (u₁ + s • (u₂ * j11))
          rw [← Int.cast_smul_eq_zsmul ℚ]; ext <;> simp <;> ring
        rw [h3] at h2
        rw [h2, Algebra.mul_smul_comm, ← Int.cast_smul_eq_zsmul ℚ, smul_comm (4 : ℚ) (((p : ℤ) : ℚ)),
          Int.cast_smul_eq_zsmul ℚ]
        congr 1; rw [← Algebra.mul_smul_comm]; congr 1; ext <;> simp
      have hcop_tot : IsCoprime (64 * (sc : ℤ) * (n₁ : ℤ)) (p : ℤ) := by
        have hcop2 : IsCoprime (2 : ℤ) (p : ℤ) := Int.isCoprime_iff_nat_coprime.mpr
          ((hp.coprime_iff_not_dvd.mpr fun h ↦ hp2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one)).symm)
        have hcop64 : IsCoprime (64 : ℤ) (p : ℤ) := by
          rw [show (64 : ℤ) = 2 ^ 6 by norm_num]; exact hcop2.pow_left
        have hcop_sc : IsCoprime (sc : ℤ) (p : ℤ) := by
          cases i₁ <;> cases i₂
          · exact isCoprime_one_left
          · exact hcop2
          · exact hcop2
          · exact isCoprime_one_left
        have hcop_n1 : IsCoprime (n₁ : ℤ) (p : ℤ) := Int.isCoprime_iff_nat_coprime.mpr
          ((hp.coprime_iff_not_dvd.mpr hp_ndvd).symm)
        exact (hcop64.mul_left hcop_sc).mul_left hcop_n1
      obtain ⟨α, β, hαβ⟩ := hcop_tot
      have hdiv_p : ∃ z ∈ bimod11 i₁ i₂, δ₁ * (u₁ + s • (u₂ * j11)) = (p : ℤ) • z := by
        refine ⟨α • (u₁ * ⟨0, 4 * qx, 4 * qy, 4 * qz⟩) + β • (δ₁ * (u₁ + s • (u₂ * j11))),
          (bimod11 i₁ i₂).add_mem
            ((bimod11 i₁ i₂).zsmul_mem (bimod11_mul_O11 i₁ i₂ hu₁ (by simpa using h4_int_O11 i₂ 0 qx qy qz)) α)
            ((bimod11 i₁ i₂).zsmul_mem hw_mem β), ?_⟩
        calc δ₁ * (u₁ + s • (u₂ * j11))
            = (1 : ℤ) • (δ₁ * (u₁ + s • (u₂ * j11))) := (one_zsmul _).symm
          _ = (α * (64 * (sc : ℤ) * (n₁ : ℤ)) + β * (p : ℤ)) • (δ₁ * (u₁ + s • (u₂ * j11))) := by rw [hαβ]
          _ = α • ((64 * (sc : ℤ) * (n₁ : ℤ)) • (δ₁ * (u₁ + s • (u₂ * j11)))) +
              β • ((p : ℤ) • (δ₁ * (u₁ + s • (u₂ * j11)))) := by
              rw [add_zsmul, mul_zsmul (δ₁ * (u₁ + s • (u₂ * j11))) α (64 * (sc : ℤ) * (n₁ : ℤ)),
                mul_zsmul (δ₁ * (u₁ + s • (u₂ * j11))) β (p : ℤ)]
          _ = α • ((p : ℤ) • (u₁ * ⟨0, 4 * qx, 4 * qy, 4 * qz⟩)) +
              β • ((p : ℤ) • (δ₁ * (u₁ + s • (u₂ * j11)))) := by rw [h64_eq]
          _ = (p : ℤ) • (α • (u₁ * ⟨0, 4 * qx, 4 * qy, 4 * qz⟩) + β • (δ₁ * (u₁ + s • (u₂ * j11)))) := by
              rw [smul_add, smul_comm α (p : ℤ), smul_comm β (p : ℤ)]
      obtain ⟨z, hz, hz_eq⟩ := hdiv_p
      rcases Int.natAbs_eq P with hP_eq | hP_eq
      · exact ⟨z, hz, by rw [hP_eq, hP_abs]; exact hz_eq⟩
      · exact ⟨-z, (bimod11 i₁ i₂).neg_mem hz, by rw [hP_eq, hP_abs, neg_smul, smul_neg, neg_neg]; exact hz_eq⟩
  -- Since `lam ^ 2 = (4 * sc * n₁) ^ 2` in the field `ZMod p` and `4 * sc * n₁ ≠ 0`,
  -- `lam = 4 * sc * n₁ ∨ lam = -(4 * sc * n₁)` (mutually exclusive)!
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hlam_sq with hpos | hneg
  · refine ⟨false, (hiff (-1) (Or.inr rfl)).mpr (by rw [hpos]; push_cast; ring), fun ε hε ↦ ?_⟩
    cases ε
    · rfl
    · exfalso
      have h1 := (hiff 1 (Or.inl rfl)).mp hε
      rw [hpos] at h1; push_cast at h1
      have h2 : (2 : ZMod p) * (4 * (sc : ZMod p) * (n₁ : ZMod p)) = 0 := by linear_combination h1
      exact mul_ne_zero h2_ne_p h4scn1_ne h2
  · refine ⟨true, (hiff 1 (Or.inl rfl)).mpr (by rw [hneg]; push_cast; ring), fun ε hε ↦ ?_⟩
    cases ε
    · exfalso
      have h1 := (hiff (-1) (Or.inr rfl)).mp hε
      rw [hneg] at h1; push_cast at h1
      have h2 : (2 : ZMod p) * (4 * (sc : ZMod p) * (n₁ : ZMod p)) = 0 := by linear_combination h1
      exact mul_ne_zero h2_ne_p h4scn1_ne h2
    · rfl

set_option maxHeartbeats 800000 in
/-- Exact multiplicativity of `mu11_16` on `sBimod11`-scaled products for all 8 triples `(i, j, k)`. -/
private lemma mu11_16_mul_sBimod (i j k : Bool) {a b : B11}
    (ha : sBimod11 i j • a ∈ bimod11 i j) (hb : sBimod11 j k • b ∈ bimod11 j k) :
    let hab : sBimod11 i k • (a * b) ∈ bimod11 i k :=
      (mem_bimod11_iff_R11_mul i k (a * b)).mpr fun r hr ↦ by
        rw [← mul_assoc]
        exact (mem_bimod11_iff_R11_mul j k b).mp hb (r * a)
          ((mem_bimod11_iff_R11_mul i j a).mp ha r hr)
    mu11_16 i k (sBimod11 i k • (a * b)) hab =
      mu11_16 i j (sBimod11 i j • a) ha * mu11_16 j k (sBimod11 j k • b) hb := by
  intro hab
  have hten : ∀ x y : B11, x * (star g12_11 * g12_11) * y = (10 : ℚ) • (x * y) := fun x y ↦ by
    rw [star_mul_g12_11]; ext <;> simp <;> ring
  have h5z : ∀ (c : ℚ) (x : B11), (5 : ℤ) • (c • x) = (5 * c) • x := fun c x ↦ by
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul]; norm_cast
  cases i <;> cases j <;> cases k
  · -- `(f, f, f)`
    change rho1_16 ⟨(1 : ℚ) • (a * b), _⟩ = rho1_16 ⟨(1 : ℚ) • a, _⟩ * rho1_16 ⟨(1 : ℚ) • b, _⟩
    rw [← map_mul]; exact rho1_16_congr (by simp)
  · -- `(f, f, t)`
    simp only [mu11_16, sBimod11, Bool.false_and, ← map_mul]
    exact rho1_16_congr (by simp [Algebra.mul_smul_comm, mul_assoc])
  · -- `(f, t, f)`
    simp only [mu11_16, sBimod11, Bool.false_and, Bool.not_false, Bool.and_self,
      Bool.false_eq_true, ite_false, ite_true, one_smul] at ha hb hab ⊢
    rw [Matrix.mul_smul, ← map_mul]
    have hprod : rho1_16 (⟨(1 / 2 : ℚ) • (a * star g12_11), I12_11_mul_star_I12_11_div2 ha g12_11_mem_I12⟩ *
        ⟨(1 / 2 : ℚ) • (g12_11 * ((2 : ℚ) • b)), by
          obtain ⟨w, hw, h⟩ := hb; rw [← h]; exact I12_11_mul_star_I12_11_div2 g12_11_mem_I12 hw⟩) =
        rho1_16 ⟨(5 : ℤ) • (a * b), O1.zsmul_mem hab 5⟩ := by
      refine rho1_16_congr ?_
      change ((1 / 2 : ℚ) • (a * star g12_11)) * ((1 / 2 : ℚ) • (g12_11 * ((2 : ℚ) • b))) = (5 : ℤ) • (a * b)
      rw [Algebra.mul_smul_comm (2 : ℚ) g12_11, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        Algebra.mul_smul_comm, smul_smul, smul_smul,
        show (a * star g12_11) * (g12_11 * b) = a * (star g12_11 * g12_11) * b by simp only [mul_assoc],
        hten, smul_smul, ← Int.cast_smul_eq_zsmul ℚ]
      congr 1; norm_num
    have h13 : (13 : ZMod 16) * ((5 : ℤ) : ZMod 16) = 1 := by decide
    calc rho1_16 ⟨a * b, hab⟩
        = (1 : ZMod 16) • rho1_16 ⟨a * b, hab⟩ := (one_smul _ _).symm
      _ = ((13 : ZMod 16) * ((5 : ℤ) : ZMod 16)) • rho1_16 ⟨a * b, hab⟩ := by rw [h13]
      _ = (13 : ZMod 16) • (((5 : ℤ) : ZMod 16) • rho1_16 ⟨a * b, hab⟩) := (smul_smul _ _ _).symm
      _ = (13 : ZMod 16) • rho1_16 ⟨(5 : ℤ) • (a * b), O1.zsmul_mem hab 5⟩ := by rw [← rho1_16_zsmul 5 ⟨a * b, hab⟩]
      _ = (13 : ZMod 16) • _ := by rw [hprod]
  · -- `(f, t, t)`
    simp only [mu11_16, sBimod11, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ite_false, one_smul] at ha hb hab ⊢
    rw [Matrix.mul_smul, ← map_mul]
    have hab' : (1 / 2 : ℚ) • (a * b * star g12_11) ∈ O1 := I12_11_mul_star_I12_11_div2 hab g12_11_mem_I12
    have hprod : rho1_16 (⟨(1 / 2 : ℚ) • (a * star g12_11), I12_11_mul_star_I12_11_div2 ha g12_11_mem_I12⟩ *
        ⟨(1 / 2 : ℚ) • (g12_11 * b * star g12_11),
          I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 hb) g12_11_mem_I12⟩) =
        rho1_16 ⟨(5 : ℤ) • ((1 / 2 : ℚ) • (a * b * star g12_11)), O1.zsmul_mem hab' 5⟩ := by
      refine rho1_16_congr ?_
      change ((1 / 2 : ℚ) • (a * star g12_11)) * ((1 / 2 : ℚ) • (g12_11 * b * star g12_11)) =
        (5 : ℤ) • ((1 / 2 : ℚ) • (a * b * star g12_11))
      rw [h5z, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        show (a * star g12_11) * (g12_11 * b * star g12_11) =
          a * (star g12_11 * g12_11) * (b * star g12_11) by simp only [mul_assoc],
        hten, smul_smul]
      congr 1; norm_num; simp only [mul_assoc]
    have h13 : (13 : ZMod 16) * ((5 : ℤ) : ZMod 16) = 1 := by decide
    calc rho1_16 ⟨(1 / 2 : ℚ) • (a * b * star g12_11), hab'⟩
        = (1 : ZMod 16) • rho1_16 ⟨(1 / 2 : ℚ) • (a * b * star g12_11), hab'⟩ := (one_smul _ _).symm
      _ = ((13 : ZMod 16) * ((5 : ℤ) : ZMod 16)) • rho1_16 ⟨(1 / 2 : ℚ) • (a * b * star g12_11), hab'⟩ := by rw [h13]
      _ = (13 : ZMod 16) • (((5 : ℤ) : ZMod 16) • rho1_16 ⟨(1 / 2 : ℚ) • (a * b * star g12_11), hab'⟩) := (smul_smul _ _ _).symm
      _ = (13 : ZMod 16) • rho1_16 ⟨(5 : ℤ) • ((1 / 2 : ℚ) • (a * b * star g12_11)), O1.zsmul_mem hab' 5⟩ := by
          rw [← rho1_16_zsmul 5 ⟨(1 / 2 : ℚ) • (a * b * star g12_11), hab'⟩]
      _ = (13 : ZMod 16) • _ := by rw [hprod]
  · -- `(t, f, f)`
    simp only [mu11_16, sBimod11, Bool.not_false, Bool.and_self, Bool.false_and,
      Bool.false_eq_true, ite_true, ite_false, one_smul] at ha hb hab ⊢
    rw [Matrix.smul_mul, ← map_mul]
    congr 1; exact rho1_16_congr (by simp [Algebra.mul_smul_comm, mul_assoc])
  · -- `(t, f, t)`
    simp only [mu11_16, sBimod11, Bool.not_false, Bool.and_self, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ite_true, ite_false, one_smul] at ha hb hab ⊢
    rw [Matrix.smul_mul, ← map_mul]
    congr 1; refine rho1_16_congr ?_
    change (1 / 2 : ℚ) • (g12_11 * (a * b) * star g12_11) =
      ((1 / 2 : ℚ) • (g12_11 * ((2 : ℚ) • a))) * ((1 / 2 : ℚ) • (b * star g12_11))
    rw [Algebra.mul_smul_comm (2 : ℚ) g12_11, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, smul_smul]
    congr 1; norm_num; simp only [mul_assoc]
  · -- `(t, t, f)`
    simp only [mu11_16, sBimod11, Bool.not_true, Bool.and_false, Bool.not_false, Bool.and_self,
      Bool.false_eq_true, ite_false, ite_true, one_smul] at ha hb hab ⊢
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul]
    have hab' : (1 / 2 : ℚ) • (g12_11 * ((2 : ℚ) • (a * b))) ∈ O1 := by
      obtain ⟨w, hw, h⟩ := hab; rw [← h]; exact I12_11_mul_star_I12_11_div2 g12_11_mem_I12 hw
    have hprod : rho1_16 (⟨(1 / 2 : ℚ) • (g12_11 * a * star g12_11),
        I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 ha) g12_11_mem_I12⟩ *
        ⟨(1 / 2 : ℚ) • (g12_11 * ((2 : ℚ) • b)), by
          obtain ⟨w, hw, h⟩ := hb; rw [← h]; exact I12_11_mul_star_I12_11_div2 g12_11_mem_I12 hw⟩) =
        rho1_16 ⟨(5 : ℤ) • ((1 / 2 : ℚ) • (g12_11 * ((2 : ℚ) • (a * b)))), O1.zsmul_mem hab' 5⟩ := by
      refine rho1_16_congr ?_
      change ((1 / 2 : ℚ) • (g12_11 * a * star g12_11)) * ((1 / 2 : ℚ) • (g12_11 * ((2 : ℚ) • b))) =
        (5 : ℤ) • ((1 / 2 : ℚ) • (g12_11 * ((2 : ℚ) • (a * b))))
      rw [h5z, Algebra.mul_smul_comm (2 : ℚ) g12_11, Algebra.mul_smul_comm (2 : ℚ) g12_11,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.mul_smul_comm, smul_smul, smul_smul, smul_smul,
        show (g12_11 * a * star g12_11) * (g12_11 * b) =
          (g12_11 * a) * (star g12_11 * g12_11) * b by simp only [mul_assoc], hten, smul_smul]
      congr 1; norm_num; simp only [mul_assoc]
    have h13 : (13 : ZMod 16) * 13 * ((5 : ℤ) : ZMod 16) = 13 := by decide
    calc (13 : ZMod 16) • rho1_16 ⟨(1 / 2 : ℚ) • (g12_11 * ((2 : ℚ) • (a * b))), hab'⟩
        = ((13 : ZMod 16) * 13 * ((5 : ℤ) : ZMod 16)) • rho1_16 ⟨(1 / 2 : ℚ) • (g12_11 * ((2 : ℚ) • (a * b))), hab'⟩ := by rw [h13]
      _ = ((13 : ZMod 16) * 13) • (((5 : ℤ) : ZMod 16) • rho1_16 ⟨(1 / 2 : ℚ) • (g12_11 * ((2 : ℚ) • (a * b))), hab'⟩) := (smul_smul _ _ _).symm
      _ = ((13 : ZMod 16) * 13) • rho1_16 ⟨(5 : ℤ) • ((1 / 2 : ℚ) • (g12_11 * ((2 : ℚ) • (a * b)))), O1.zsmul_mem hab' 5⟩ := by
          rw [← rho1_16_zsmul 5 ⟨(1 / 2 : ℚ) • (g12_11 * ((2 : ℚ) • (a * b))), hab'⟩]
      _ = ((13 : ZMod 16) * 13) • _ := by rw [hprod]
  · -- `(t, t, t)`
    simp only [mu11_16, sBimod11, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ite_false, one_smul] at ha hb hab ⊢
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul]
    have hab' : (1 / 2 : ℚ) • (g12_11 * (a * b) * star g12_11) ∈ O1 :=
      I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 hab) g12_11_mem_I12
    have hprod : rho1_16 (⟨(1 / 2 : ℚ) • (g12_11 * a * star g12_11),
        I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 ha) g12_11_mem_I12⟩ *
        ⟨(1 / 2 : ℚ) • (g12_11 * b * star g12_11),
          I12_11_mul_star_I12_11_div2 (I12_11_mul_O2 g12_11_mem_I12 hb) g12_11_mem_I12⟩) =
        rho1_16 ⟨(5 : ℤ) • ((1 / 2 : ℚ) • (g12_11 * (a * b) * star g12_11)), O1.zsmul_mem hab' 5⟩ := by
      refine rho1_16_congr ?_
      change ((1 / 2 : ℚ) • (g12_11 * a * star g12_11)) * ((1 / 2 : ℚ) • (g12_11 * b * star g12_11)) =
        (5 : ℤ) • ((1 / 2 : ℚ) • (g12_11 * (a * b) * star g12_11))
      rw [h5z, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        show (g12_11 * a * star g12_11) * (g12_11 * b * star g12_11) =
          (g12_11 * a) * (star g12_11 * g12_11) * (b * star g12_11) by simp only [mul_assoc],
        hten, smul_smul]
      congr 1; norm_num; simp only [mul_assoc]
    have h13 : (13 : ZMod 16) * 13 * ((5 : ℤ) : ZMod 16) = 13 := by decide
    calc (13 : ZMod 16) • rho1_16 ⟨(1 / 2 : ℚ) • (g12_11 * (a * b) * star g12_11), hab'⟩
        = ((13 : ZMod 16) * 13 * ((5 : ℤ) : ZMod 16)) • rho1_16 ⟨(1 / 2 : ℚ) • (g12_11 * (a * b) * star g12_11), hab'⟩ := by rw [h13]
      _ = ((13 : ZMod 16) * 13) • (((5 : ℤ) : ZMod 16) • rho1_16 ⟨(1 / 2 : ℚ) • (g12_11 * (a * b) * star g12_11), hab'⟩) := (smul_smul _ _ _).symm
      _ = ((13 : ZMod 16) * 13) • rho1_16 ⟨(5 : ℤ) • ((1 / 2 : ℚ) • (g12_11 * (a * b) * star g12_11)), O1.zsmul_mem hab' 5⟩ := by
          rw [← rho1_16_zsmul 5 ⟨(1 / 2 : ℚ) • (g12_11 * (a * b) * star g12_11), hab'⟩]
      _ = ((13 : ZMod 16) * 13) • _ := by rw [hprod]

/-- Given a nonzero ideal `𝔞` of `𝓞 K` and `x : X11 D`, with `x' := clKAct11 (ClassGroup.mk0 𝔞) x`,
there exists `h ≠ 0` such that `idealProd11 x.out.2.1 (R11 x.out.1) 𝔞.1 = (R11 x'.out.1).map (mulRight h)`,
`x'.out.2.1 z = h * x.out.2.1 z * invB11 h`, and `nrd h * sc(x'.out.1) = absNorm 𝔞.1 * sc(x.out.1)`. -/
private lemma idealAct_rep_of_X11 {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))) (x : X11 D) :
    let x' := clKAct11 hD_neg hD_fund (ClassGroup.mk0 𝔞) x
    ∃ (h : B11) (_ : h ≠ 0),
      idealProd11 x.out.2.1 (R11 x.out.1) 𝔞.1 = (R11 x'.out.1).map (AddMonoidHom.mulRight h) ∧
      (∀ z, x'.out.2.1 z = h * x.out.2.1 z * invB11 h) ∧
      nrd h * (if x'.out.1 then (2 : ℚ) else 1) =
        (Ideal.absNorm 𝔞.1 : ℚ) * (if x.out.1 then (2 : ℚ) else 1) := by
  set x' := clKAct11 hD_neg hD_fund (ClassGroup.mk0 𝔞) x
  have h𝔞_ne : 𝔞.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2
  obtain ⟨j, g, hg, hL_eq, hφ'⟩ := idealProd11_rep hD_neg hD_fund x.out.1 x.out.2.1 x.out.2.2 𝔞.1 h𝔞_ne
  have hact : (⟦⟨j, ⟨(conjB11 hg).toAlgHom.comp x.out.2.1, hφ'⟩⟩⟧ : X11 D) = ⟦x'.out⟧ := by
    rw [Quotient.out_eq]
    have h1 := idealAct11_eq_of_rep hD_neg hD_fund 𝔞.1 h𝔞_ne x.out.2.2 hg hL_eq hφ'
    rw [← h1]
    show idealAct11 hD_neg hD_fund 𝔞.1 h𝔞_ne ⟦x.out⟧ = clKAct11 hD_neg hD_fund (ClassGroup.mk0 𝔞) x
    rw [Quotient.out_eq, clKAct11_mk0]
  obtain ⟨hj, u, hu⟩ := Quotient.exact hact
  dsimp only at hj u hu
  let h : B11 := (u.1 : B11) * g
  have hu_ne : (u.1 : B11) ≠ 0 := unit_O11_ne_zero j u
  have hh_ne : h ≠ 0 := fun h0 ↦ hg (by
    have := congrArg (invB11 (u.1 : B11) * ·) h0
    rwa [← mul_assoc, invB11_mul hu_ne, one_mul, mul_zero] at this)
  have hinv_h : invB11 h = invB11 g * invB11 (u.1 : B11) := by
    have hmul : h * (invB11 g * invB11 (u.1 : B11)) = 1 := by
      dsimp only [h]; rw [mul_assoc, ← mul_assoc g, mul_invB11 hg, one_mul, mul_invB11 hu_ne]
    have := congrArg (invB11 h * ·) hmul
    rw [← mul_assoc, invB11_mul hh_ne, one_mul, mul_one] at this
    exact this.symm
  have hφ'_eq : ∀ z, x'.out.2.1 z = h * x.out.2.1 z * invB11 h := fun z ↦ by
    have hz := hu z
    change x'.out.2.1 z = (u.1 : B11) * (g * x.out.2.1 z * invB11 g) * invB11 (u.1 : B11) at hz
    rw [hz, hinv_h]; dsimp only [h]; simp only [mul_assoc]
  have hL_h : idealProd11 x.out.2.1 (R11 x.out.1) 𝔞.1 = (R11 x'.out.1).map (AddMonoidHom.mulRight h) := by
    rw [hL_eq, ← hj]
    ext z; constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨a * (u.inv : B11), (mul_mem_R11_iff j _).mpr u.inv.2 a ha, ?_⟩
      change a * (u.inv : B11) * ((u.1 : B11) * g) = a * g
      rw [← mul_assoc, mul_assoc a, show (u.inv : B11) * (u.1 : B11) = 1 from congrArg Subtype.val u.inv_val, mul_one]
    · rintro ⟨a, ha, rfl⟩
      refine ⟨a * (u.1 : B11), (mul_mem_R11_iff j _).mpr u.1.2 a ha, mul_assoc a (u.1 : B11) g⟩
  exact ⟨h, hh_ne, hL_h, hφ'_eq, nrd_idealProd11_rep hD_neg hD_fund 𝔞.1 h𝔞_ne x.out.2.2 hh_ne hL_h⟩

set_option maxHeartbeats 600000 in
/-- Sign-flip at an even prime discriminant `P₀ ∈ {-4, 8, -8}` when `2 ∤ n₁`:
under `T_{P₀}` (`v₁' = h₁ * v₁ * invB11 h₂`, `v₂' = h₁ * v₂ * invB11 (j11Conj h₂)`),
the gluing condition at `P₀` is flipped! -/
private lemma even_flip_at_P0_11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    {P₀ : ℤ} (hP₀ : P₀ ∈ GrossGenus.primeDiscrsOf hD_fund)
    (hp2 : GrossTraceLocal.primeOfPrimeDiscr P₀ = 2)
    {i₁ i₂ i₁' i₂' : Bool} {φ₁ : Emb11 D i₁} {φ₂ : Emb11 D i₂}
    {φ₁' : Emb11 D i₁'} {φ₂' : Emb11 D i₂'}
    {h₁ h₂ : B11} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (hh₁_bi : sBimod11 i₁' i₁ • h₁ ∈ bimod11 i₁' i₁)
    (hh₂_bi : sBimod11 i₂' i₂ • h₂ ∈ bimod11 i₂' i₂)
    (hh₁_nrd : nrd h₁ * (if i₁' then (2 : ℚ) else 1) = 2 * (if i₁ then (2 : ℚ) else 1))
    (hh₂_nrd : nrd h₂ * (if i₂' then (2 : ℚ) else 1) = 2 * (if i₂ then (2 : ℚ) else 1))
    (hh₁_conj : ∀ z, φ₁'.1 z = h₁ * φ₁.1 z * invB11 h₁)
    (hh₂_conj : ∀ z, φ₂'.1 z = h₂ * φ₂.1 z * invB11 h₂)
    {u₁ u₂ u₁' u₂' : B11}
    (hu₁ : u₁ ∈ bimod11 i₁ i₂) (hu₂ : u₂ ∈ bimod11 i₁ i₂)
    (hu₁' : u₁' ∈ bimod11 i₁' i₂') (hu₂' : u₂' ∈ bimod11 i₁' i₂')
    (hc₁ : φ₁.1 ⟨0, 1⟩ * u₁ = u₁ * φ₂.1 ⟨0, 1⟩)
    (hc₂ : φ₁.1 ⟨0, 1⟩ * (u₂ * j11) = -(u₂ * j11) * φ₂.1 ⟨0, 1⟩)
    (hc₁' : φ₁'.1 ⟨0, 1⟩ * u₁' = u₁' * φ₂'.1 ⟨0, 1⟩)
    (hc₂' : φ₁'.1 ⟨0, 1⟩ * (u₂' * j11) = -(u₂' * j11) * φ₂'.1 ⟨0, 1⟩)
    (hu₁'_eq : (sBimod11 i₁' i₂')⁻¹ • u₁' * h₂ = h₁ * ((sBimod11 i₁ i₂)⁻¹ • u₁))
    (hu₂'_eq : (sBimod11 i₁' i₂')⁻¹ • (u₂' * j11) * h₂ = h₁ * ((sBimod11 i₁ i₂)⁻¹ • (u₂ * j11)))
    {n₁ n₂ m : ℕ} (hn₁ : nrd u₁ = nrdScale11 i₁ i₂ * (n₁ : ℚ))
    (hn₂ : nrd u₂ = nrdScale11 i₁ i₂ * (n₂ : ℚ))
    (hn₁' : nrd u₁' = nrdScale11 i₁' i₂' * (n₁ : ℚ))
    (hn₂' : nrd u₂' = nrdScale11 i₁' i₂' * (n₂ : ℚ))
    (hsum : n₁ + 11 * n₂ = m * D.natAbs) (h2_ndvd : ¬ 2 ∣ n₁) :
    (∃ z ∈ bimod11 i₁' i₂', φ₁'.1 ⟨0, 1⟩ * (u₁' + u₂' * j11) = P₀ • z) ↔
      ¬ (∃ z ∈ bimod11 i₁ i₂, φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11) = P₀ • z) := by
  have hP₀_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP₀
  have hP₀_even : P₀ = -4 ∨ P₀ = 8 ∨ P₀ = -8 := by
    rcases TauCeti.Multiquadratic.isPrimeDiscriminant_iff.mp hP₀_pd with h1 | h2
    · exact TauCeti.Multiquadratic.isEvenPrimeDiscriminant_iff.mp h1
    · exfalso
      obtain ⟨q, _, hq_odd, rfl⟩ := h2
      have hodd : Odd (TauCeti.Multiquadratic.oddPrimeDiscriminant q).natAbs := by
        rw [TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs q]; exact hq_odd
      obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP₀_pd
      rw [hp2] at hkP_eq
      have : 2 ∣ (TauCeti.Multiquadratic.oddPrimeDiscriminant q).natAbs := by
        rw [hkP_eq]; exact dvd_pow_self 2 (by omega)
      obtain ⟨r, hr⟩ := hodd; obtain ⟨s, hs⟩ := this; omega
  have hP₀_dvd_D : P₀ ∣ D := dvd_of_mem_primeDiscrsOf11 hD_fund hP₀
  have h4D : (4 : ℤ) ∣ D := dvd_trans (by rcases hP₀_even with rfl | rfl | rfl <;> norm_num) hP₀_dvd_D
  obtain ⟨d₀, hd₀⟩ := h4D
  have hd₀_mod4 : d₀ % 4 = 2 ∨ d₀ % 4 = 3 := by
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨hmod, _⟩ | ⟨_, _, h4⟩
    · omega
    · have : D / 4 = d₀ := by omega
      rw [this] at h4; exact h4
  -- Common `ω` setup for any `(i, φ)`:
  have hω_setup : ∀ (i : Bool) (φ : Emb11 D i),
      ∃ (hω : φ.1 ⟨0, 1 / 2⟩ ∈ O11 i) (P : (Matrix (Fin 2) (Fin 2) (ZMod 16))ˣ),
        P.1 * mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) (by cases i <;> exact hω) * P.inv =
          !![0, 1; (d₀ : ZMod 16), 0] := by
    intro i φ
    have hω : φ.1 ⟨0, 1 / 2⟩ ∈ O11 i := by
      have h1 : (⟨0, 1 / 2⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = omegaD D - ⟨((2 * d₀ : ℤ) : ℚ), 0⟩ := by
        apply QuadraticAlgebra.ext
        · simp only [omegaD, QuadraticAlgebra.re_sub, hd₀]; push_cast; ring
        · simp only [omegaD, QuadraticAlgebra.im_sub]; ring
      rw [h1, map_sub]
      have h2 : φ.1 ⟨((2 * d₀ : ℤ) : ℚ), 0⟩ = ((2 * d₀ : ℤ) : B11) := by
        change φ.1 (algebraMap ℚ _ ((2 * d₀ : ℤ) : ℚ)) = _; rw [AlgHom.commutes]; ext <;> simp
      rw [h2]; exact (O11 i).sub_mem φ.2 (intCast_mem (O11 i) (2 * d₀))
    have hω_sq : φ.1 ⟨0, 1 / 2⟩ * φ.1 ⟨0, 1 / 2⟩ = (d₀ : B11) := by
      rw [← map_mul]
      have : (⟨0, 1 / 2⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) * ⟨0, 1 / 2⟩ = algebraMap ℚ _ (d₀ : ℚ) := by
        change (⟨0, 1 / 2⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) * ⟨0, 1 / 2⟩ = ⟨(d₀ : ℚ), 0⟩
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, hd₀]; push_cast; ring
        · simp only [QuadraticAlgebra.im_mul]; ring
      rw [this, AlgHom.commutes]; ext <;> simp
    have h1_mem : (1 : B11) ∈ bimod11 i i := by cases i <;> [exact O1.one_mem; exact O2.one_mem]
    have hω_bi : φ.1 ⟨0, 1 / 2⟩ ∈ bimod11 i i := by cases i <;> exact hω
    have htr : mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) hω_bi 0 0 + mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) hω_bi 1 1 = 0 := by
      have hn_ω : nrd (φ.1 ⟨0, 1 / 2⟩) = nrdScale11 i i * ((-d₀).natAbs : ℚ) := by
        rw [nrd_algHom_B11 hD_neg φ.1 ⟨0, 1 / 2⟩, show nrdScale11 i i = 1 by simp [nrdScale11], one_mul]
        have hpos : 0 < -d₀ := by omega
        have h1 : ((-d₀).natAbs : ℤ) = -d₀ := Int.natAbs_of_nonneg hpos.le
        have h2 : (((-d₀).natAbs : ℤ) : ℚ) = ((-d₀ : ℤ) : ℚ) := by rw [h1]
        rw [Int.cast_natCast, Int.cast_neg] at h2; rw [h2, hd₀]; push_cast; ring
      have hn_1ω : nrd (1 + φ.1 ⟨0, 1 / 2⟩) = nrdScale11 i i * ((1 - d₀).natAbs : ℚ) := by
        have hsum1 : (1 : B11) + φ.1 ⟨0, 1 / 2⟩ = φ.1 ⟨1, 1 / 2⟩ := by
          have : (⟨1, 1 / 2⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = 1 + ⟨0, 1 / 2⟩ := by
            apply QuadraticAlgebra.ext
            · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_one]; ring
            · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_one]; ring
          rw [this, map_add, map_one]
        rw [hsum1, nrd_algHom_B11 hD_neg φ.1 ⟨1, 1 / 2⟩, show nrdScale11 i i = 1 by simp [nrdScale11], one_mul]
        have hpos : 0 < 1 - d₀ := by omega
        have h1 : ((1 - d₀).natAbs : ℤ) = 1 - d₀ := Int.natAbs_of_nonneg hpos.le
        have h2 : (((1 - d₀).natAbs : ℤ) : ℚ) = ((1 - d₀ : ℤ) : ℚ) := by rw [h1]
        rw [Int.cast_natCast, Int.cast_sub, Int.cast_one] at h2; rw [h2, hd₀]; push_cast; ring
      have hu : uScale11_16 i i = 1 := by cases i <;> rfl
      have hdet_ω : (mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) hω_bi).det = -(d₀ : ZMod 16) := by
        have h := det_mu11_16 i i hω_bi hn_ω; rw [hu, one_mul] at h
        have hpos : 0 < -d₀ := by omega
        have hnat : ((-d₀).natAbs : ℤ) = -d₀ := Int.natAbs_of_nonneg hpos.le
        rw [h, ← Int.cast_natCast, hnat, Int.cast_neg]
      have hdet_1ω : (1 + mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) hω_bi).det = 1 - (d₀ : ZMod 16) := by
        have h := det_mu11_16 i i ((bimod11 i i).add_mem h1_mem hω_bi) hn_1ω
        rw [mu11_16_add i i h1_mem hω_bi, mu11_16_one i, hu, one_mul] at h
        have hpos : 0 < 1 - d₀ := by omega
        have hnat : ((1 - d₀).natAbs : ℤ) = 1 - d₀ := Int.natAbs_of_nonneg hpos.le
        rw [h, ← Int.cast_natCast, hnat, Int.cast_sub, Int.cast_one]
      have hexp : (1 + mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) hω_bi).det =
          1 + (mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) hω_bi 0 0 + mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) hω_bi 1 1) +
          (mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) hω_bi).det := by simp [Matrix.det_fin_two]; ring
      linear_combination hdet_1ω - hexp - hdet_ω
    have hsq : mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) hω_bi * mu11_16 i i (φ.1 ⟨0, 1 / 2⟩) hω_bi =
        (d₀ : ZMod 16) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 16)) := by
      rw [← mu11_16_mul_left i i hω hω_bi]
      have heq : φ.1 ⟨0, 1 / 2⟩ * φ.1 ⟨0, 1 / 2⟩ = d₀ • (1 : B11) := by rw [hω_sq]; simp
      have hmu : mu11_16 i i (φ.1 ⟨0, 1 / 2⟩ * φ.1 ⟨0, 1 / 2⟩) (O11_mul_bimod11 i i hω hω_bi) =
          mu11_16 i i (d₀ • (1 : B11)) ((bimod11 i i).zsmul_mem h1_mem d₀) := by congr 1
      rw [hmu, mu11_16_zsmul i i d₀ h1_mem, mu11_16_one i]
    obtain ⟨P, hP⟩ := exists_conj_omega0_16 hd₀_mod4 _ htr hsq
    exact ⟨hω, P, hP⟩
  obtain ⟨hω₁, P₁, hP₁⟩ := hω_setup i₁ φ₁
  obtain ⟨hω₂, P₂, hP₂⟩ := hω_setup i₂ φ₂
  obtain ⟨hω₁', P₁', hP₁'⟩ := hω_setup i₁' φ₁'
  obtain ⟨hω₂', P₂', hP₂'⟩ := hω_setup i₂' φ₂'
  set Ω₀ : Matrix (Fin 2) (Fin 2) (ZMod 16) := !![0, 1; (d₀ : ZMod 16), 0]
  have hu₂j : u₂ * j11 ∈ bimod11 i₁ i₂ := bimod11_mul_O11 i₁ i₂ hu₂ (j11_mem_O11 i₂)
  have hu₂'j : u₂' * j11 ∈ bimod11 i₁' i₂' := bimod11_mul_O11 i₁' i₂' hu₂' (j11_mem_O11 i₂')
  set U₁ := P₁.1 * mu11_16 i₁ i₂ u₁ hu₁ * P₂.inv
  set U₂ := P₁.1 * mu11_16 i₁ i₂ (u₂ * j11) hu₂j * P₂.inv
  set U₁' := P₁'.1 * mu11_16 i₁' i₂' u₁' hu₁' * P₂'.inv
  set U₂' := P₁'.1 * mu11_16 i₁' i₂' (u₂' * j11) hu₂'j * P₂'.inv
  set H₁ := P₁'.1 * mu11_16 i₁' i₁ (sBimod11 i₁' i₁ • h₁) hh₁_bi * P₁.inv
  set H₂ := P₂'.1 * mu11_16 i₂' i₂ (sBimod11 i₂' i₂ • h₂) hh₂_bi * P₂.inv
  -- Intertwining in `M₂(ZMod 16)`:
  have h2ω : ∀ (i : Bool) (φ : Emb11 D i), φ.1 ⟨0, 1⟩ = (2 : ℤ) • φ.1 ⟨0, 1 / 2⟩ := fun i φ ↦ by
    have : (⟨0, 1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = (2 : ℤ) • ⟨0, 1 / 2⟩ := by rw [two_zsmul]; ext <;> norm_num
    rw [this, map_zsmul]
  have hcomm_of : ∀ {a b : Bool} {ψ₁ : Emb11 D a} {ψ₂ : Emb11 D b}
      (hωa : ψ₁.1 ⟨0, 1 / 2⟩ ∈ O11 a) (hωb : ψ₂.1 ⟨0, 1 / 2⟩ ∈ O11 b)
      {Pa Pb : (Matrix (Fin 2) (Fin 2) (ZMod 16))ˣ}
      (hPa : Pa.1 * mu11_16 a a (ψ₁.1 ⟨0, 1 / 2⟩) (by cases a <;> exact hωa) * Pa.inv = Ω₀)
      (hPb : Pb.1 * mu11_16 b b (ψ₂.1 ⟨0, 1 / 2⟩) (by cases b <;> exact hωb) * Pb.inv = Ω₀)
      {w : B11} (hw : w ∈ bimod11 a b),
      (ψ₁.1 ⟨0, 1⟩ * w = w * ψ₂.1 ⟨0, 1⟩ →
        Ω₀ * (Pa.1 * mu11_16 a b w hw * Pb.inv) = (Pa.1 * mu11_16 a b w hw * Pb.inv) * Ω₀) ∧
      (ψ₁.1 ⟨0, 1⟩ * w = -w * ψ₂.1 ⟨0, 1⟩ →
        Ω₀ * (Pa.1 * mu11_16 a b w hw * Pb.inv) = -((Pa.1 * mu11_16 a b w hw * Pb.inv) * Ω₀)) := by
    intro a b ψ₁ ψ₂ hωa hωb Pa Pb hPa hPb w hw
    have hhalf : ∀ x : B11, (1 / 2 : ℚ) • ((2 : ℤ) • x) = x := fun x ↦ by
      rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_ofNat, smul_smul]; norm_num
    constructor
    · intro hc
      have hωc : ψ₁.1 ⟨0, 1 / 2⟩ * w = w * ψ₂.1 ⟨0, 1 / 2⟩ := by
        rw [h2ω, h2ω, smul_mul_assoc, mul_smul_comm] at hc
        have h1 := congrArg ((1 / 2 : ℚ) • ·) hc; rwa [hhalf, hhalf] at h1
      have h1 : mu11_16 a a (ψ₁.1 ⟨0, 1 / 2⟩) (by cases a <;> exact hωa) * mu11_16 a b w hw =
          mu11_16 a b w hw * mu11_16 b b (ψ₂.1 ⟨0, 1 / 2⟩) (by cases b <;> exact hωb) := by
        rw [← mu11_16_mul_left a b hωa hw, ← mu11_16_mul_right a b hw hωb]; congr 1
      calc Ω₀ * (Pa.1 * mu11_16 a b w hw * Pb.inv)
          = (Pa.1 * mu11_16 a a (ψ₁.1 ⟨0, 1 / 2⟩) (by cases a <;> exact hωa) * Pa.inv) *
              (Pa.1 * mu11_16 a b w hw * Pb.inv) := by rw [hPa]
        _ = Pa.1 * (mu11_16 a a (ψ₁.1 ⟨0, 1 / 2⟩) (by cases a <;> exact hωa) * mu11_16 a b w hw) * Pb.inv := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Pa.inv Pa.1, Pa.inv_val, Matrix.one_mul]
        _ = Pa.1 * (mu11_16 a b w hw * mu11_16 b b (ψ₂.1 ⟨0, 1 / 2⟩) (by cases b <;> exact hωb)) * Pb.inv := by rw [h1]
        _ = (Pa.1 * mu11_16 a b w hw * Pb.inv) * Ω₀ := by
            conv_rhs => rw [← hPb]
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Pb.inv Pb.1, Pb.inv_val, Matrix.one_mul]
    · intro hc
      have hωc : ψ₁.1 ⟨0, 1 / 2⟩ * w = -(w * ψ₂.1 ⟨0, 1 / 2⟩) := by
        rw [h2ω, h2ω, smul_mul_assoc, neg_mul, mul_smul_comm] at hc
        have h1 := congrArg ((1 / 2 : ℚ) • ·) hc; rwa [hhalf, smul_neg, hhalf] at h1
      have h1 : mu11_16 a a (ψ₁.1 ⟨0, 1 / 2⟩) (by cases a <;> exact hωa) * mu11_16 a b w hw =
          -(mu11_16 a b w hw * mu11_16 b b (ψ₂.1 ⟨0, 1 / 2⟩) (by cases b <;> exact hωb)) := by
        rw [← mu11_16_mul_left a b hωa hw, ← mu11_16_mul_right a b hw hωb]
        have hneg : mu11_16 a b (-(w * ψ₂.1 ⟨0, 1 / 2⟩)) ((bimod11 a b).neg_mem (bimod11_mul_O11 a b hw hωb)) =
            -mu11_16 a b (w * ψ₂.1 ⟨0, 1 / 2⟩) (bimod11_mul_O11 a b hw hωb) := by
          have h1' := mu11_16_zsmul a b (-1) (bimod11_mul_O11 a b hw hωb)
          have h2' : mu11_16 a b (-(w * ψ₂.1 ⟨0, 1 / 2⟩)) ((bimod11 a b).neg_mem (bimod11_mul_O11 a b hw hωb)) =
              mu11_16 a b ((-1 : ℤ) • (w * ψ₂.1 ⟨0, 1 / 2⟩)) ((bimod11 a b).zsmul_mem (bimod11_mul_O11 a b hw hωb) (-1)) := by
            congr 1; simp
          rw [h2', h1']; simp
        rw [← hneg]; congr 1
      calc Ω₀ * (Pa.1 * mu11_16 a b w hw * Pb.inv)
          = (Pa.1 * mu11_16 a a (ψ₁.1 ⟨0, 1 / 2⟩) (by cases a <;> exact hωa) * Pa.inv) *
              (Pa.1 * mu11_16 a b w hw * Pb.inv) := by rw [hPa]
        _ = Pa.1 * (mu11_16 a a (ψ₁.1 ⟨0, 1 / 2⟩) (by cases a <;> exact hωa) * mu11_16 a b w hw) * Pb.inv := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Pa.inv Pa.1, Pa.inv_val, Matrix.one_mul]
        _ = Pa.1 * (-(mu11_16 a b w hw * mu11_16 b b (ψ₂.1 ⟨0, 1 / 2⟩) (by cases b <;> exact hωb))) * Pb.inv := by rw [h1]
        _ = -((Pa.1 * mu11_16 a b w hw * Pb.inv) * Ω₀) := by
            conv_rhs => rw [← hPb]
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Pb.inv Pb.1, Pb.inv_val, Matrix.one_mul]
  have hU₁_comm : Ω₀ * U₁ = U₁ * Ω₀ := (hcomm_of hω₁ hω₂ hP₁ hP₂ hu₁).1 hc₁
  have hU₂_anti : Ω₀ * U₂ = -(U₂ * Ω₀) := (hcomm_of hω₁ hω₂ hP₁ hP₂ hu₂j).2 hc₂
  have hU₁'_comm : Ω₀ * U₁' = U₁' * Ω₀ := (hcomm_of hω₁' hω₂' hP₁' hP₂' hu₁').1 hc₁'
  have hU₂'_anti : Ω₀ * U₂' = -(U₂' * Ω₀) := (hcomm_of hω₁' hω₂' hP₁' hP₂' hu₂'j).2 hc₂'
  have hH₁_comm : Ω₀ * H₁ = H₁ * Ω₀ := (hcomm_of hω₁' hω₁ hP₁' hP₁ hh₁_bi).1 (by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; congr 1
    rw [hh₁_conj ⟨0, 1⟩, mul_assoc, invB11_mul hh₁, mul_one])
  have hH₂_comm : Ω₀ * H₂ = H₂ * Ω₀ := (hcomm_of hω₂' hω₂ hP₂' hP₂ hh₂_bi).1 (by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; congr 1
    rw [hh₂_conj ⟨0, 1⟩, mul_assoc, invB11_mul hh₂, mul_one])
  -- Key matrix identities `U₁' * H₂ = H₁ * U₁` and `U₂' * H₂ = H₁ * U₂` from `mu11_16_mul_sBimod`!
  have hU₁'_H₂ : U₁' * H₂ = H₁ * U₁ := by
    have hmulL := mu11_16_mul_sBimod i₁' i₂' i₂ (a := (sBimod11 i₁' i₂')⁻¹ • u₁') (b := h₂)
      (by rwa [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₁' i₂'), one_smul]) hh₂_bi
    have hmulR := mu11_16_mul_sBimod i₁' i₁ i₂ (a := h₁) (b := (sBimod11 i₁ i₂)⁻¹ • u₁)
      hh₁_bi (by rwa [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₁ i₂), one_smul])
    have heq_mu : mu11_16 i₁' i₂' u₁' hu₁' * mu11_16 i₂' i₂ (sBimod11 i₂' i₂ • h₂) hh₂_bi =
        mu11_16 i₁' i₁ (sBimod11 i₁' i₁ • h₁) hh₁_bi * mu11_16 i₁ i₂ u₁ hu₁ := by
      have hL : mu11_16 i₁' i₂' (sBimod11 i₁' i₂' • ((sBimod11 i₁' i₂')⁻¹ • u₁'))
          (by rwa [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₁' i₂'), one_smul]) = mu11_16 i₁' i₂' u₁' hu₁' := by
        congr 1; rw [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₁' i₂'), one_smul]
      have hR : mu11_16 i₁ i₂ (sBimod11 i₁ i₂ • ((sBimod11 i₁ i₂)⁻¹ • u₁))
          (by rwa [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₁ i₂), one_smul]) = mu11_16 i₁ i₂ u₁ hu₁ := by
        congr 1; rw [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₁ i₂), one_smul]
      rw [← hL, ← hmulL, ← hR, ← hmulR]; congr 1; rw [hu₁'_eq]
    dsimp only [U₁', H₂, H₁, U₁]
    calc (P₁'.1 * mu11_16 i₁' i₂' u₁' hu₁' * P₂'.inv) * (P₂'.1 * mu11_16 i₂' i₂ (sBimod11 i₂' i₂ • h₂) hh₂_bi * P₂.inv)
        = P₁'.1 * (mu11_16 i₁' i₂' u₁' hu₁' * mu11_16 i₂' i₂ (sBimod11 i₂' i₂ • h₂) hh₂_bi) * P₂.inv := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P₂'.inv P₂'.1, P₂'.inv_val, Matrix.one_mul]
      _ = P₁'.1 * (mu11_16 i₁' i₁ (sBimod11 i₁' i₁ • h₁) hh₁_bi * mu11_16 i₁ i₂ u₁ hu₁) * P₂.inv := by rw [heq_mu]
      _ = (P₁'.1 * mu11_16 i₁' i₁ (sBimod11 i₁' i₁ • h₁) hh₁_bi * P₁.inv) * (P₁.1 * mu11_16 i₁ i₂ u₁ hu₁ * P₂.inv) := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P₁.inv P₁.1, P₁.inv_val, Matrix.one_mul]
  have hU₂'_H₂ : U₂' * H₂ = H₁ * U₂ := by
    have hmulL := mu11_16_mul_sBimod i₁' i₂' i₂ (a := (sBimod11 i₁' i₂')⁻¹ • (u₂' * j11)) (b := h₂)
      (by rwa [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₁' i₂'), one_smul]) hh₂_bi
    have hmulR := mu11_16_mul_sBimod i₁' i₁ i₂ (a := h₁) (b := (sBimod11 i₁ i₂)⁻¹ • (u₂ * j11))
      hh₁_bi (by rwa [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₁ i₂), one_smul])
    have heq_mu : mu11_16 i₁' i₂' (u₂' * j11) hu₂'j * mu11_16 i₂' i₂ (sBimod11 i₂' i₂ • h₂) hh₂_bi =
        mu11_16 i₁' i₁ (sBimod11 i₁' i₁ • h₁) hh₁_bi * mu11_16 i₁ i₂ (u₂ * j11) hu₂j := by
      have hL : mu11_16 i₁' i₂' (sBimod11 i₁' i₂' • ((sBimod11 i₁' i₂')⁻¹ • (u₂' * j11)))
          (by rwa [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₁' i₂'), one_smul]) =
          mu11_16 i₁' i₂' (u₂' * j11) hu₂'j := by
        congr 1; rw [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₁' i₂'), one_smul]
      have hR : mu11_16 i₁ i₂ (sBimod11 i₁ i₂ • ((sBimod11 i₁ i₂)⁻¹ • (u₂ * j11)))
          (by rwa [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₁ i₂), one_smul]) =
          mu11_16 i₁ i₂ (u₂ * j11) hu₂j := by
        congr 1; rw [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero i₁ i₂), one_smul]
      rw [← hL, ← hmulL, ← hR, ← hmulR]; congr 1; rw [hu₂'_eq]
    dsimp only [U₂', H₂, H₁, U₂]
    calc (P₁'.1 * mu11_16 i₁' i₂' (u₂' * j11) hu₂'j * P₂'.inv) * (P₂'.1 * mu11_16 i₂' i₂ (sBimod11 i₂' i₂ • h₂) hh₂_bi * P₂.inv)
        = P₁'.1 * (mu11_16 i₁' i₂' (u₂' * j11) hu₂'j * mu11_16 i₂' i₂ (sBimod11 i₂' i₂ • h₂) hh₂_bi) * P₂.inv := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P₂'.inv P₂'.1, P₂'.inv_val, Matrix.one_mul]
      _ = P₁'.1 * (mu11_16 i₁' i₁ (sBimod11 i₁' i₁ • h₁) hh₁_bi * mu11_16 i₁ i₂ (u₂ * j11) hu₂j) * P₂.inv := by rw [heq_mu]
      _ = (P₁'.1 * mu11_16 i₁' i₁ (sBimod11 i₁' i₁ • h₁) hh₁_bi * P₁.inv) * (P₁.1 * mu11_16 i₁ i₂ (u₂ * j11) hu₂j * P₂.inv) := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P₁.inv P₁.1, P₁.inv_val, Matrix.one_mul]
  -- Extract coordinates of `U₁, U₂, U₁', U₂', H₁, H₂`:
  have hcomm_coords : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 16), Ω₀ * M = M * Ω₀ →
      M 1 0 = (d₀ : ZMod 16) * M 0 1 ∧ M 1 1 = M 0 0 := fun M hM ↦
    ⟨by have := congrArg (fun N : Matrix (Fin 2) (Fin 2) (ZMod 16) ↦ N 0 0) hM
        simpa [Ω₀, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using this,
     by have := congrArg (fun N : Matrix (Fin 2) (Fin 2) (ZMod 16) ↦ N 0 1) hM
        simpa [Ω₀, Matrix.mul_apply, Fin.sum_univ_two] using this⟩
  have hanti_coords : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 16), Ω₀ * M = -(M * Ω₀) →
      M 1 0 = -((d₀ : ZMod 16) * M 0 1) ∧ M 1 1 = -M 0 0 := fun M hM ↦
    ⟨by have := congrArg (fun N : Matrix (Fin 2) (Fin 2) (ZMod 16) ↦ N 0 0) hM
        simpa [Ω₀, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using this,
     by have := congrArg (fun N : Matrix (Fin 2) (Fin 2) (ZMod 16) ↦ N 0 1) hM
        simpa [Ω₀, Matrix.mul_apply, Fin.sum_univ_two] using this⟩
  set x := U₁ 0 0; set y := U₁ 0 1; obtain ⟨hU₁_10, hU₁_11⟩ := hcomm_coords U₁ hU₁_comm
  set u := U₂ 0 0; set v := U₂ 0 1; obtain ⟨hU₂_10, hU₂_11⟩ := hanti_coords U₂ hU₂_anti
  set x' := U₁' 0 0; set y' := U₁' 0 1; obtain ⟨hU₁'_10, hU₁'_11⟩ := hcomm_coords U₁' hU₁'_comm
  set u' := U₂' 0 0; set v' := U₂' 0 1; obtain ⟨hU₂'_10, hU₂'_11⟩ := hanti_coords U₂' hU₂'_anti
  set a₁ := H₁ 0 0; set b₁ := H₁ 0 1; obtain ⟨hH₁_10, hH₁_11⟩ := hcomm_coords H₁ hH₁_comm
  set a₂ := H₂ 0 0; set b₂ := H₂ 0 1; obtain ⟨hH₂_10, hH₂_11⟩ := hcomm_coords H₂ hH₂_comm
  -- Scalar equations from `U₁' * H₂ = H₁ * U₁` and `U₂' * H₂ = H₁ * U₂`:
  have heq1_0 : x' * a₂ + (d₀ : ZMod 16) * y' * b₂ = a₁ * x + (d₀ : ZMod 16) * b₁ * y := by
    have := congrArg (fun N : Matrix (Fin 2) (Fin 2) (ZMod 16) ↦ N 0 0) hU₁'_H₂
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hH₂_10, hU₁_10] at this
    linear_combination this
  have heq1_1 : x' * b₂ + y' * a₂ = a₁ * y + b₁ * x := by
    have := congrArg (fun N : Matrix (Fin 2) (Fin 2) (ZMod 16) ↦ N 0 1) hU₁'_H₂
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hH₂_11, hU₁_11] at this
    linear_combination this
  have heq2_0 : u' * a₂ + (d₀ : ZMod 16) * v' * b₂ = a₁ * u - (d₀ : ZMod 16) * b₁ * v := by
    have := congrArg (fun N : Matrix (Fin 2) (Fin 2) (ZMod 16) ↦ N 0 0) hU₂'_H₂
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hH₂_10, hU₂_10] at this
    linear_combination this
  have heq2_1 : u' * b₂ + v' * a₂ = a₁ * v - b₁ * u := by
    have := congrArg (fun N : Matrix (Fin 2) (Fin 2) (ZMod 16) ↦ N 0 1) hU₂'_H₂
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hH₂_11, hU₂_11] at this
    linear_combination this
  -- Norms / determinants mod 16:
  have hunit_det : ∀ P : (Matrix (Fin 2) (Fin 2) (ZMod 16))ˣ, IsUnit P.1.det := fun P ↦ by
    have h1 : P.1.det * P.inv.det = 1 := by rw [← Matrix.det_mul, P.val_inv, Matrix.det_one]
    exact ⟨⟨P.1.det, P.inv.det, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  have hunit_det_inv : ∀ P : (Matrix (Fin 2) (Fin 2) (ZMod 16))ˣ, IsUnit P.inv.det := fun P ↦ by
    have h1 : P.inv.det * P.1.det = 1 := by rw [← Matrix.det_mul, P.inv_val, Matrix.det_one]
    exact ⟨⟨P.inv.det, P.1.det, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  have hodd_zmod16 : ∀ k : ℕ, ¬ 2 ∣ k → IsUnit (k : ZMod 16) := fun k hk ↦ by
    have hcop : Nat.Coprime k 16 :=
      (Nat.coprime_pow_right_iff (by norm_num : 0 < 4) k 2).mpr ((Nat.prime_two.coprime_iff_not_dvd.mpr hk).symm)
    exact (ZMod.isUnit_iff_coprime k 16).mpr hcop
  have hdet_U1_unit : IsUnit (x ^ 2 - (d₀ : ZMod 16) * y ^ 2) := by
    have h1 : x ^ 2 - (d₀ : ZMod 16) * y ^ 2 = U₁.det := by simp [Matrix.det_fin_two, x, y, hU₁_10, hU₁_11]; ring
    rw [h1]; simp only [U₁, Matrix.det_mul, det_mu11_16 i₁ i₂ hu₁ hn₁]
    exact ((hunit_det P₁).mul ((isUnit_uScale11_16 i₁ i₂).mul (hodd_zmod16 n₁ h2_ndvd))).mul (hunit_det_inv P₂)
  have hdet_U1'_unit : IsUnit (x' ^ 2 - (d₀ : ZMod 16) * y' ^ 2) := by
    have h1 : x' ^ 2 - (d₀ : ZMod 16) * y' ^ 2 = U₁'.det := by simp [Matrix.det_fin_two, x', y', hU₁'_10, hU₁'_11]; ring
    rw [h1]; simp only [U₁', Matrix.det_mul, det_mu11_16 i₁' i₂' hu₁' hn₁']
    exact ((hunit_det P₁').mul ((isUnit_uScale11_16 i₁' i₂').mul (hodd_zmod16 n₁ h2_ndvd))).mul (hunit_det_inv P₂')
  have h2_ndvd_n2 : ¬ 2 ∣ n₂ := by
    intro h2n2
    have h2D : 2 ∣ D.natAbs := by
      have : 4 ∣ D.natAbs := Int.natAbs_dvd_natAbs.mpr ⟨d₀, hd₀⟩
      exact dvd_trans (by norm_num) this
    have h2m : 2 ∣ m * D.natAbs := dvd_mul_of_dvd_right h2D m
    rw [← hsum] at h2m
    exact h2_ndvd ((Nat.dvd_add_left (dvd_mul_of_dvd_right h2n2 11)).mp h2m)
  have hdet_U2_unit : IsUnit (u ^ 2 - (d₀ : ZMod 16) * v ^ 2) := by
    have h1 : -(u ^ 2 - (d₀ : ZMod 16) * v ^ 2) = U₂.det := by simp [Matrix.det_fin_two, u, v, hU₂_10, hU₂_11]; ring
    have hn₂j : nrd (u₂ * j11) = nrdScale11 i₁ i₂ * ((11 * n₂ : ℕ) : ℚ) := by
      rw [nrd_mul_B11, hn₂, nrd_j11]; push_cast; ring
    have hneg : IsUnit (-(u ^ 2 - (d₀ : ZMod 16) * v ^ 2)) := by
      rw [h1]; simp only [U₂, Matrix.det_mul, det_mu11_16 i₁ i₂ hu₂j hn₂j]
      have h11 : ¬ 2 ∣ 11 * n₂ := fun h ↦ by
        rcases Nat.prime_two.dvd_mul.mp h with h1' | h2'
        · omega
        · exact h2_ndvd_n2 h2'
      exact ((hunit_det P₁).mul ((isUnit_uScale11_16 i₁ i₂).mul (hodd_zmod16 (11 * n₂) h11))).mul (hunit_det_inv P₂)
    simpa using hneg.neg
  have hdet_U2'_unit : IsUnit (u' ^ 2 - (d₀ : ZMod 16) * v' ^ 2) := by
    have h1 : -(u' ^ 2 - (d₀ : ZMod 16) * v' ^ 2) = U₂'.det := by simp [Matrix.det_fin_two, u', v', hU₂'_10, hU₂'_11]; ring
    have hn₂'j : nrd (u₂' * j11) = nrdScale11 i₁' i₂' * ((11 * n₂ : ℕ) : ℚ) := by
      rw [nrd_mul_B11, hn₂', nrd_j11]; push_cast; ring
    have hneg : IsUnit (-(u' ^ 2 - (d₀ : ZMod 16) * v' ^ 2)) := by
      rw [h1]; simp only [U₂', Matrix.det_mul, det_mu11_16 i₁' i₂' hu₂'j hn₂'j]
      have h11 : ¬ 2 ∣ 11 * n₂ := fun h ↦ by
        rcases Nat.prime_two.dvd_mul.mp h with h1' | h2'
        · omega
        · exact h2_ndvd_n2 h2'
      exact ((hunit_det P₁').mul ((isUnit_uScale11_16 i₁' i₂').mul (hodd_zmod16 (11 * n₂) h11))).mul (hunit_det_inv P₂')
    simpa using hneg.neg
  -- `det Hₖ = unit * 2` in `ZMod 16`:
  have hdet_H : ∀ (a b : Bool) (h : B11) (hh_bi : sBimod11 a b • h ∈ bimod11 a b)
      (hh_nrd : nrd h * (if a then (2 : ℚ) else 1) = 2 * (if b then (2 : ℚ) else 1))
      (Pa Pb : (Matrix (Fin 2) (Fin 2) (ZMod 16))ˣ),
      ∃ w : (ZMod 16)ˣ, (Pa.1 * mu11_16 a b (sBimod11 a b • h) hh_bi * Pb.inv).det = w.1 * 2 := by
    intro a b h hh_bi hh_nrd Pa Pb
    have hn : nrd (sBimod11 a b • h) = nrdScale11 a b * ((2 : ℕ) : ℚ) := by
      have h1 : nrd (sBimod11 a b • h) = (sBimod11 a b) ^ 2 * nrd h := by simp [nrd]; ring
      rw [h1]; cases a <;> cases b <;> simp [sBimod11, nrdScale11] at hh_nrd ⊢ <;> linarith
    have hu : IsUnit (Pa.1.det * uScale11_16 a b * Pb.inv.det) :=
      ((hunit_det Pa).mul (isUnit_uScale11_16 a b)).mul (hunit_det_inv Pb)
    obtain ⟨w, hw⟩ := hu
    refine ⟨w, ?_⟩
    simp only [Matrix.det_mul, det_mu11_16 a b hh_bi hn, Nat.cast_ofNat]
    calc Pa.1.det * (uScale11_16 a b * 2) * Pb.inv.det
        = (Pa.1.det * uScale11_16 a b * Pb.inv.det) * 2 := by ring
      _ = w.1 * 2 := by rw [hw]
  obtain ⟨w₁, hw₁⟩ := hdet_H i₁' i₁ h₁ hh₁_bi hh₁_nrd P₁' P₁
  obtain ⟨w₂, hw₂⟩ := hdet_H i₂' i₂ h₂ hh₂_bi hh₂_nrd P₂' P₂
  have hdet_H1 : a₁ ^ 2 - (d₀ : ZMod 16) * b₁ ^ 2 = w₁.1 * 2 := by
    have : a₁ ^ 2 - (d₀ : ZMod 16) * b₁ ^ 2 = H₁.det := by simp [Matrix.det_fin_two, a₁, b₁, hH₁_10, hH₁_11]; ring
    exact this.trans hw₁
  have hdet_H2 : a₂ ^ 2 - (d₀ : ZMod 16) * b₂ ^ 2 = w₂.1 * 2 := by
    have : a₂ ^ 2 - (d₀ : ZMod 16) * b₂ ^ 2 = H₂.det := by simp [Matrix.det_fin_two, a₂, b₂, hH₂_10, hH₂_11]; ring
    exact this.trans hw₂
  -- Gluing iff `P₀.natAbs ∣ 2 • (Ω₀ * (U₁ + U₂))` for BOTH `(u₁, u₂)` and `(u₁', u₂')`:
  have hglue_iff : ∀ {a b : Bool} {ψ₁ : Emb11 D a} {ψ₂ : Emb11 D b}
      (hωa : ψ₁.1 ⟨0, 1 / 2⟩ ∈ O11 a)
      {Pa Pb : (Matrix (Fin 2) (Fin 2) (ZMod 16))ˣ}
      (hPa : Pa.1 * mu11_16 a a (ψ₁.1 ⟨0, 1 / 2⟩) (by cases a <;> exact hωa) * Pa.inv = Ω₀)
      {v₁ v₂ : B11} (hv₁ : v₁ ∈ bimod11 a b) (hv₂ : v₂ ∈ bimod11 a b)
      (hv₂j : v₂ * j11 ∈ bimod11 a b),
      let M₁ := Pa.1 * mu11_16 a b v₁ hv₁ * Pb.inv
      let M₂ := Pa.1 * mu11_16 a b (v₂ * j11) hv₂j * Pb.inv
      (∃ z ∈ bimod11 a b, ψ₁.1 ⟨0, 1⟩ * (v₁ + v₂ * j11) = P₀ • z) ↔
        ∀ r c : Fin 2, ((P₀.natAbs : ℤ) : ZMod 16) ∣ ((2 : ZMod 16) • (Ω₀ * (M₁ + M₂))) r c := by
    intro a b ψ₁ ψ₂ hωa Pa Pb hPa v₁ v₂ hv₁ hv₂ hv₂j M₁ M₂
    have hdiv16 : P₀.natAbs ∣ 16 := by rcases hP₀_even with rfl | rfl | rfl <;> norm_num
    have hsign : (∃ z ∈ bimod11 a b, ψ₁.1 ⟨0, 1⟩ * (v₁ + v₂ * j11) = P₀ • z) ↔
        (∃ z ∈ bimod11 a b, ψ₁.1 ⟨0, 1⟩ * (v₁ + v₂ * j11) = (P₀.natAbs : ℤ) • z) := by
      rcases Int.natAbs_eq P₀ with h | h
      · exact ⟨fun ⟨z, hz, heq⟩ ↦ ⟨z, hz, by rwa [← h]⟩, fun ⟨z, hz, heq⟩ ↦ ⟨z, hz, by rwa [h]⟩⟩
      · exact ⟨fun ⟨z, hz, heq⟩ ↦ ⟨-z, (bimod11 a b).neg_mem hz, by rw [smul_neg, ← neg_smul, ← h]; exact heq⟩,
          fun ⟨z, hz, heq⟩ ↦ ⟨-z, (bimod11 a b).neg_mem hz, by rw [h, neg_smul, smul_neg, neg_neg]; exact heq⟩⟩
    have hmem_lhs : ψ₁.1 ⟨0, 1⟩ * (v₁ + v₂ * j11) ∈ bimod11 a b := by
      rw [h2ω, smul_mul_assoc]
      exact (bimod11 a b).zsmul_mem (O11_mul_bimod11 a b hωa ((bimod11 a b).add_mem hv₁ hv₂j)) 2
    have hmu_eq : Pa.1 * mu11_16 a b (ψ₁.1 ⟨0, 1⟩ * (v₁ + v₂ * j11)) hmem_lhs * Pb.inv =
        (2 : ZMod 16) • (Ω₀ * (M₁ + M₂)) := by
      have h1 : mu11_16 a b (ψ₁.1 ⟨0, 1⟩ * (v₁ + v₂ * j11)) hmem_lhs =
          (2 : ZMod 16) • (mu11_16 a a (ψ₁.1 ⟨0, 1 / 2⟩) (by cases a <;> exact hωa) *
            (mu11_16 a b v₁ hv₁ + mu11_16 a b (v₂ * j11) hv₂j)) := by
        have h2 : ψ₁.1 ⟨0, 1⟩ * (v₁ + v₂ * j11) = (2 : ℤ) • (ψ₁.1 ⟨0, 1 / 2⟩ * (v₁ + v₂ * j11)) := by
          rw [h2ω, smul_mul_assoc]
        have hmem_add : v₁ + v₂ * j11 ∈ bimod11 a b := (bimod11 a b).add_mem hv₁ hv₂j
        have hmem_prod : ψ₁.1 ⟨0, 1 / 2⟩ * (v₁ + v₂ * j11) ∈ bimod11 a b := O11_mul_bimod11 a b hωa hmem_add
        have hmem2 : (2 : ℤ) • (ψ₁.1 ⟨0, 1 / 2⟩ * (v₁ + v₂ * j11)) ∈ bimod11 a b :=
          (bimod11 a b).zsmul_mem hmem_prod 2
        have h3 := mu11_16_zsmul a b 2 hmem_prod
        have hmu_congr : ∀ {x y : B11} {hx : x ∈ bimod11 a b} {hy : y ∈ bimod11 a b},
            x = y → mu11_16 a b x hx = mu11_16 a b y hy := fun h ↦ by subst h; rfl
        have h4 : mu11_16 a b (ψ₁.1 ⟨0, 1⟩ * (v₁ + v₂ * j11)) hmem_lhs =
            mu11_16 a b ((2 : ℤ) • (ψ₁.1 ⟨0, 1 / 2⟩ * (v₁ + v₂ * j11))) hmem2 := hmu_congr h2
        rw [h4, h3, mu11_16_mul_left a b hωa hmem_add, mu11_16_add, Int.cast_ofNat]
      rw [h1, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc Pa.1 * (mu11_16 a a (ψ₁.1 ⟨0, 1 / 2⟩) (by cases a <;> exact hωa) *
              (mu11_16 a b v₁ hv₁ + mu11_16 a b (v₂ * j11) hv₂j)) * Pb.inv
          = (Pa.1 * mu11_16 a a (ψ₁.1 ⟨0, 1 / 2⟩) (by cases a <;> exact hωa) * Pa.inv) *
              (Pa.1 * (mu11_16 a b v₁ hv₁ + mu11_16 a b (v₂ * j11) hv₂j) * Pb.inv) := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Pa.inv Pa.1, Pa.inv_val, Matrix.one_mul]
        _ = Ω₀ * (M₁ + M₂) := by rw [hPa, Matrix.mul_add, Matrix.add_mul]
    rw [hsign, mu11_16_dvd_iff a b hmem_lhs P₀.natAbs hdiv16]
    constructor
    · intro h r c
      rw [← hmu_eq]; simp only [Matrix.mul_apply]
      refine Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left ?_ _
      exact Finset.dvd_sum fun l _ ↦ dvd_mul_of_dvd_right (h l k) _
    · intro h r c
      have hinv : mu11_16 a b (ψ₁.1 ⟨0, 1⟩ * (v₁ + v₂ * j11)) hmem_lhs =
          Pa.inv * ((2 : ZMod 16) • (Ω₀ * (M₁ + M₂))) * Pb.1 := by
        rw [← hmu_eq]; simp only [Matrix.mul_assoc, Pb.inv_val, Matrix.mul_one]
        rw [← Matrix.mul_assoc Pa.inv Pa.1, Pa.inv_val, Matrix.one_mul]
      rw [hinv]; simp only [Matrix.mul_apply]
      refine Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left ?_ _
      exact Finset.dvd_sum fun l _ ↦ dvd_mul_of_dvd_right (h l k) _
  have hgi' := hglue_iff (ψ₂ := φ₂') (Pb := P₂') hω₁' hP₁' hu₁' hu₂' hu₂'j
  dsimp only at hgi'
  have hgi := hglue_iff (ψ₂ := φ₂) (Pb := P₂) hω₁ hP₁ hu₁ hu₂ hu₂j
  dsimp only at hgi
  rw [hgi', hgi]
  have hM_eq : (2 : ZMod 16) • (Ω₀ * (U₁ + U₂)) =
      !![2 * ((d₀ : ZMod 16) * (y - v)), 2 * (x - u);
         2 * ((d₀ : ZMod 16) * (x + u)), 2 * ((d₀ : ZMod 16) * (y + v))] := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [Ω₀, Matrix.vecMul, dotProduct, Fin.sum_univ_two, x, y, u, v, hU₁_10, hU₁_11, hU₂_10, hU₂_11] <;> ring
  have hM'_eq : (2 : ZMod 16) • (Ω₀ * (U₁' + U₂')) =
      !![2 * ((d₀ : ZMod 16) * (y' - v')), 2 * (x' - u');
         2 * ((d₀ : ZMod 16) * (x' + u')), 2 * ((d₀ : ZMod 16) * (y' + v'))] := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [Ω₀, Matrix.vecMul, dotProduct, Fin.sum_univ_two, x', y', u', v', hU₁'_10, hU₁'_11, hU₂'_10, hU₂'_11] <;> ring
  rw [hM_eq, hM'_eq]
  -- Now split `P₀ = -4` vs `P₀ = ±8`!
  rcases hP₀_even with rfl | rfl | rfl
  · -- Case `P₀ = -4` (`d₀ % 4 = 3`): reduce to `ZMod 4`!
    have hd₀_3 : d₀ % 4 = 3 := by
      rcases hd₀_mod4 with h2 | h3
      · exfalso
        have hD_prod := GrossGenus.primeDiscrsOf_prod hD_fund
        have hD' : (∏ Q ∈ (GrossGenus.primeDiscrsOf hD_fund).erase (-4), Q) * (-4) = D := by
          rw [mul_comm, Finset.mul_prod_erase (GrossGenus.primeDiscrsOf hD_fund) (fun x ↦ x) hP₀, hD_prod]
        have hD'_odd : Odd (∏ Q ∈ (GrossGenus.primeDiscrsOf hD_fund).erase (-4), Q) := by
          have : ∀ S : Finset ℤ, (∀ Q ∈ S, Odd Q) → Odd (∏ Q ∈ S, Q) := by
            intro S; induction S using Finset.induction with
            | empty => intro _; exact odd_one
            | @insert Q S₀ hQ ih =>
              intro h; rw [Finset.prod_insert hQ]
              exact (h Q (Finset.mem_insert_self Q S₀)).mul (ih fun R hR ↦ h R (Finset.mem_insert_of_mem hR))
          refine this _ fun Q hQ ↦ ?_
          have hcop := GrossGenus.isCoprime_of_mem_primeDiscrsOf hD_fund hP₀
            (Finset.mem_of_mem_erase hQ) (Finset.ne_of_mem_erase hQ).symm
          obtain ⟨a, b, hab⟩ := hcop
          have h2nd : ¬ (2 : ℤ) ∣ Q := fun ⟨r, hr⟩ ↦ by
            have : 2 * (b * r - 2 * a) = 1 := by rw [hr] at hab; linarith
            omega
          exact ⟨(Q - 1) / 2, by omega⟩
        obtain ⟨r, hr⟩ := hD'_odd; rw [hr] at hD'; omega
      · exact h3
    let f4 : ZMod 16 →+* ZMod 4 := ZMod.castHom (by norm_num) (ZMod 4)
    have hd₀_f4 : f4 (d₀ : ZMod 16) = -1 := by
      have : (d₀ : ZMod 4) = ((-1 : ℤ) : ZMod 4) := by
        rw [ZMod.intCast_eq_intCast_iff, Int.ModEq]; omega
      simpa [f4] using this
    have h4_iff : ∀ (X Y U V : ZMod 16),
        (∀ r c : Fin 2, (((-4 : ℤ).natAbs : ℤ) : ZMod 16) ∣
          (!![2 * ((d₀ : ZMod 16) * (Y - V)), 2 * (X - U);
              2 * ((d₀ : ZMod 16) * (X + U)), 2 * ((d₀ : ZMod 16) * (Y + V))] : Matrix (Fin 2) (Fin 2) (ZMod 16)) r c) ↔
        ((2 : ZMod 4) ∣ f4 X - f4 U ∧ (2 : ZMod 4) ∣ f4 Y - f4 V) := by
      intro X Y U V
      have h2_iff : ∀ a : ZMod 16, (4 : ZMod 16) ∣ 2 * a ↔ (2 : ZMod 4) ∣ f4 a := fun a ↦ by
        constructor
        · rintro ⟨q, hq⟩
          have h2a : (2 : ZMod 4) ∣ f4 a := by
            have h1 : (16 : ℤ) ∣ 2 * (a.val : ℤ) - 4 * q.val := by
              rw [show (16 : ℤ) = ((16 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
              push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hq]; ring
            have : a.val % 2 = 0 := by omega
            refine ⟨((a.val / 2 : ℕ) : ZMod 4), ?_⟩
            have hnat : a.val = 2 * (a.val / 2) := by omega
            have hcast : (a.val : ZMod 4) = 2 * ((a.val / 2 : ℕ) : ZMod 4) := by
              rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, ← hnat]
            simpa [f4] using hcast
          exact h2a
        · rintro ⟨q, hq⟩
          have hmod0 : a.val % 2 = 0 := by
            have h1 : (a.val : ZMod 4) = 2 * q := by simpa [f4] using hq
            have h2 : (4 : ℤ) ∣ (a.val : ℤ) - 2 * q.val := by
              rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
              push_cast; rw [ZMod.natCast_zmod_val, h1]; ring
            omega
          refine ⟨((a.val / 2 : ℕ) : ZMod 16), ?_⟩
          have hnat : a.val = 2 * (a.val / 2) := by omega
          have hcast : (a.val : ZMod 16) = 2 * ((a.val / 2 : ℕ) : ZMod 16) := by
            rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, ← hnat]
          rw [ZMod.natCast_zmod_val] at hcast
          conv_lhs => rw [hcast]
          ring
      constructor
      · intro h
        have h00 := h 0 0; have h01 := h 0 1
        change (4 : ZMod 16) ∣ 2 * ((d₀ : ZMod 16) * (Y - V)) at h00
        change (4 : ZMod 16) ∣ 2 * (X - U) at h01
        have hxu := (h2_iff (X - U)).mp h01
        have hyv := (h2_iff ((d₀ : ZMod 16) * (Y - V))).mp h00
        rw [map_sub] at hxu
        rw [map_mul, hd₀_f4, map_sub] at hyv
        refine ⟨hxu, ?_⟩
        rw [neg_one_mul] at hyv
        exact dvd_neg.mp hyv
      · rintro ⟨hxu, hyv⟩ r c
        have hxu' : (2 : ZMod 4) ∣ f4 (X - U) := by simpa [map_sub] using hxu
        have hyv' : (2 : ZMod 4) ∣ f4 (Y - V) := by simpa [map_sub] using hyv
        have hxpu' : (2 : ZMod 4) ∣ f4 (X + U) := by
          rw [map_add, show f4 X + f4 U = (f4 X - f4 U) + 2 * f4 U by ring]; exact dvd_add hxu ⟨f4 U, rfl⟩
        have hypv' : (2 : ZMod 4) ∣ f4 (Y + V) := by
          rw [map_add, show f4 Y + f4 V = (f4 Y - f4 V) + 2 * f4 V by ring]; exact dvd_add hyv ⟨f4 V, rfl⟩
        fin_cases r <;> fin_cases c
        · change (4 : ZMod 16) ∣ 2 * ((d₀ : ZMod 16) * (Y - V))
          exact (h2_iff _).mpr (by rw [map_mul]; exact dvd_mul_of_dvd_right hyv' _)
        · change (4 : ZMod 16) ∣ 2 * (X - U); exact (h2_iff _).mpr hxu'
        · change (4 : ZMod 16) ∣ 2 * ((d₀ : ZMod 16) * (X + U))
          exact (h2_iff _).mpr (by rw [map_mul]; exact dvd_mul_of_dvd_right hxpu' _)
        · change (4 : ZMod 16) ∣ 2 * ((d₀ : ZMod 16) * (Y + V))
          exact (h2_iff _).mpr (by rw [map_mul]; exact dvd_mul_of_dvd_right hypv' _)
    rw [h4_iff x' y' u' v', h4_iff x y u v]
    -- Solve in `ZMod 4` using the 4 equations from `U₁' * H₂ = H₁ * U₁` and `U₂' * H₂ = H₁ * U₂`!
    have hodd_H : ∀ (A B : ZMod 16) (w : (ZMod 16)ˣ), A ^ 2 - (d₀ : ZMod 16) * B ^ 2 = w.1 * 2 →
        IsUnit (f4 A) ∧ IsUnit (f4 B) := by
      intro A B w hw
      have h1 := congrArg f4 hw
      simp only [map_sub, map_mul, map_pow, map_ofNat, hd₀_f4] at h1
      have hw4 : IsUnit (f4 w.1) := (isUnit_iff_exists_inv.mpr ⟨f4 w.inv, by rw [← map_mul, w.val_inv, map_one]⟩)
      have h2eq : f4 A ^ 2 + f4 B ^ 2 = 2 := by
        have haux : ∀ u : ZMod 4, IsUnit u → u * 2 = 2 := by decide
        rw [haux (f4 w.1) hw4] at h1; linear_combination h1
      have haux2 : ∀ a b : ZMod 4, a ^ 2 + b ^ 2 = 2 → IsUnit a ∧ IsUnit b := by decide
      exact haux2 (f4 A) (f4 B) h2eq
    obtain ⟨ha₁_u, hb₁_u⟩ := hodd_H a₁ b₁ w₁ hdet_H1
    obtain ⟨ha₂_u, hb₂_u⟩ := hodd_H a₂ b₂ w₂ hdet_H2
    have h4_x' : (2 : ZMod 4) * f4 x' = (f4 a₁ * f4 a₂ + f4 b₁ * f4 b₂) * f4 x + (f4 a₁ * f4 b₂ - f4 b₁ * f4 a₂) * f4 y := by
      have e0 := congrArg f4 heq1_0; have e1 := congrArg f4 heq1_1
      simp only [map_add, map_mul, hd₀_f4] at e0 e1
      have h2a2 : f4 a₂ ^ 2 + f4 b₂ ^ 2 = 2 := by
        have haux : ∀ a b : ZMod 4, IsUnit a → IsUnit b → a ^ 2 + b ^ 2 = 2 := by decide
        exact haux _ _ ha₂_u hb₂_u
      linear_combination f4 a₂ * e0 + f4 b₂ * e1 - f4 x' * h2a2
    have h4_y' : (2 : ZMod 4) * f4 y' = (f4 b₁ * f4 a₂ - f4 a₁ * f4 b₂) * f4 x + (f4 a₁ * f4 a₂ + f4 b₁ * f4 b₂) * f4 y := by
      have e0 := congrArg f4 heq1_0; have e1 := congrArg f4 heq1_1
      simp only [map_add, map_mul, hd₀_f4] at e0 e1
      have h2a2 : f4 a₂ ^ 2 + f4 b₂ ^ 2 = 2 := by
        have haux : ∀ a b : ZMod 4, IsUnit a → IsUnit b → a ^ 2 + b ^ 2 = 2 := by decide
        exact haux _ _ ha₂_u hb₂_u
      linear_combination -f4 b₂ * e0 + f4 a₂ * e1 - f4 y' * h2a2
    have h4_u' : (2 : ZMod 4) * f4 u' = (f4 a₁ * f4 a₂ - f4 b₁ * f4 b₂) * f4 u + (-(f4 a₁ * f4 b₂) - f4 b₁ * f4 a₂) * f4 v := by
      have e0 := congrArg f4 heq2_0; have e1 := congrArg f4 heq2_1
      simp only [map_add, map_sub, map_mul, hd₀_f4] at e0 e1
      have h2a2 : f4 a₂ ^ 2 + f4 b₂ ^ 2 = 2 := by
        have haux : ∀ a b : ZMod 4, IsUnit a → IsUnit b → a ^ 2 + b ^ 2 = 2 := by decide
        exact haux _ _ ha₂_u hb₂_u
      have h1 : (2 : ZMod 4) * f4 u' = (f4 a₁ * f4 a₂ - f4 b₁ * f4 b₂) * f4 u +
          (f4 a₁ * f4 b₂ + f4 b₁ * f4 a₂) * f4 v := by
        linear_combination f4 a₂ * e0 + f4 b₂ * e1 - f4 u' * h2a2
      have h2 : f4 a₁ * f4 b₂ + f4 b₁ * f4 a₂ = -(f4 a₁ * f4 b₂) - f4 b₁ * f4 a₂ := by
        have haux : ∀ A₁ B₁ A₂ B₂ : ZMod 4,
            A₁ * B₂ + B₁ * A₂ = 0 ∨ A₁ * B₂ + B₁ * A₂ = 2 →
            A₁ * B₂ + B₁ * A₂ = -(A₁ * B₂) - B₁ * A₂ := by decide
        have hunit4' : ∀ a : ZMod 4, IsUnit a → a = 1 ∨ a = 3 := fun a ha ↦ by
          obtain ⟨u, hu⟩ := ha
          have hu' : u.1 = 1 ∨ u.1 = 3 := by
            have := u.val_inv; revert this; generalize u.1 = x; generalize u.inv = y; decide +revert
          rwa [hu] at hu'
        apply haux
        rcases hunit4' _ ha₁_u with c1 | c1 <;> rcases hunit4' _ hb₁_u with c2 | c2 <;>
          rcases hunit4' _ ha₂_u with c3 | c3 <;> rcases hunit4' _ hb₂_u with c4 | c4 <;>
          rw [c1, c2, c3, c4] <;> decide
      rw [h1, h2]
    have h4_v' : (2 : ZMod 4) * f4 v' = (-(f4 b₁ * f4 a₂) - f4 a₁ * f4 b₂) * f4 u + (f4 a₁ * f4 a₂ - f4 b₁ * f4 b₂) * f4 v := by
      have e0 := congrArg f4 heq2_0; have e1 := congrArg f4 heq2_1
      simp only [map_add, map_sub, map_mul, hd₀_f4] at e0 e1
      have h2a2 : f4 a₂ ^ 2 + f4 b₂ ^ 2 = 2 := by
        have haux : ∀ a b : ZMod 4, IsUnit a → IsUnit b → a ^ 2 + b ^ 2 = 2 := by decide
        exact haux _ _ ha₂_u hb₂_u
      linear_combination -f4 b₂ * e0 + f4 a₂ * e1 - f4 v' * h2a2
    -- Note `f4 x ^ 2 + f4 y ^ 2` and `f4 u ^ 2 + f4 v ^ 2` are units in `ZMod 4`!
    have hxy_u : IsUnit (f4 x ^ 2 + f4 y ^ 2) := by
      have h1 : f4 (x ^ 2 - (d₀ : ZMod 16) * y ^ 2) = f4 x ^ 2 + f4 y ^ 2 := by
        simp only [map_sub, map_mul, map_pow, hd₀_f4]; ring
      rw [← h1]; exact hdet_U1_unit.map f4
    have huv_u : IsUnit (f4 u ^ 2 + f4 v ^ 2) := by
      have h1 : f4 (u ^ 2 - (d₀ : ZMod 16) * v ^ 2) = f4 u ^ 2 + f4 v ^ 2 := by
        simp only [map_sub, map_mul, map_pow, hd₀_f4]; ring
      rw [← h1]; exact hdet_U2_unit.map f4
    -- Either `a₁ a₂ + b₁ b₂ = 2` (so `a₁ a₂ - b₁ b₂ = 0`, `a₁ b₂ - b₁ a₂ = 0`, `a₁ b₂ + b₁ a₂ = 2`)
    -- OR `a₁ a₂ + b₁ b₂ = 0` (so `a₁ a₂ - b₁ b₂ = 2`, `a₁ b₂ - b₁ a₂ = 2`, `a₁ b₂ + b₁ a₂ = 0`)!
    have hcase_ab : (f4 a₁ * f4 a₂ + f4 b₁ * f4 b₂ = 2 ∧ f4 a₁ * f4 b₂ - f4 b₁ * f4 a₂ = 0 ∧
          f4 a₁ * f4 a₂ - f4 b₁ * f4 b₂ = 0 ∧ -(f4 a₁ * f4 b₂) - f4 b₁ * f4 a₂ = 2) ∨
        (f4 a₁ * f4 a₂ + f4 b₁ * f4 b₂ = 0 ∧ f4 a₁ * f4 b₂ - f4 b₁ * f4 a₂ = 2 ∧
          f4 a₁ * f4 a₂ - f4 b₁ * f4 b₂ = 2 ∧ -(f4 a₁ * f4 b₂) - f4 b₁ * f4 a₂ = 0) := by
      have hunit4 : ∀ a : ZMod 4, IsUnit a → a = 1 ∨ a = 3 := fun a ha ↦ by
        obtain ⟨u, hu⟩ := ha
        have hu' : u.1 = 1 ∨ u.1 = 3 := by
          have := u.val_inv; revert this; generalize u.1 = x; generalize u.inv = y; decide +revert
        rwa [hu] at hu'
      rcases hunit4 _ ha₁_u with h1 | h1 <;> rcases hunit4 _ hb₁_u with h2 | h2 <;>
        rcases hunit4 _ ha₂_u with h3 | h3 <;> rcases hunit4 _ hb₂_u with h4 | h4 <;>
        rw [h1, h2, h3, h4] <;> decide
    have h2_eq_iff : ∀ a b : ZMod 4, (2 : ZMod 4) * a = 2 * b → (2 : ZMod 4) ∣ a - b := by decide
    have hflip_mod2 : ∀ X Y U V : ZMod 4, IsUnit (X ^ 2 + Y ^ 2) → IsUnit (U ^ 2 + V ^ 2) →
        (((2 : ZMod 4) ∣ X - V ∧ (2 : ZMod 4) ∣ Y - U) ↔ ¬ ((2 : ZMod 4) ∣ X - U ∧ (2 : ZMod 4) ∣ Y - V)) := by decide
    have htrans_mod2 : ∀ A B C : ZMod 4, (2 : ZMod 4) ∣ A - B → ((2 : ZMod 4) ∣ A - C ↔ (2 : ZMod 4) ∣ B - C) := by decide
    rcases hcase_ab with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
    · have hxx' : (2 : ZMod 4) ∣ f4 x' - f4 x := h2_eq_iff _ _ (by rw [h4_x', c1, c2]; ring)
      have hyy' : (2 : ZMod 4) ∣ f4 y' - f4 y := h2_eq_iff _ _ (by rw [h4_y', c1, show f4 b₁ * f4 a₂ - f4 a₁ * f4 b₂ = 0 by linear_combination -c2]; ring)
      have hu'v : (2 : ZMod 4) ∣ f4 u' - f4 v := h2_eq_iff _ _ (by rw [h4_u', c3, c4]; ring)
      have hv'u : (2 : ZMod 4) ∣ f4 v' - f4 u := h2_eq_iff _ _ (by rw [h4_v', c3, show -(f4 b₁ * f4 a₂) - f4 a₁ * f4 b₂ = 2 by linear_combination c4]; ring)
      have h1 : ((2 : ZMod 4) ∣ f4 x' - f4 u') ↔ ((2 : ZMod 4) ∣ f4 x - f4 v) := by
        rw [htrans_mod2 _ _ _ hxx']
        have : f4 x - f4 u' = (f4 x - f4 v) - (f4 u' - f4 v) := by ring
        have haux : ∀ A B C : ZMod 4, (2 : ZMod 4) ∣ B - C → ((2 : ZMod 4) ∣ A - B ↔ (2 : ZMod 4) ∣ A - C) := by decide
        exact haux _ _ _ hu'v
      have h2 : ((2 : ZMod 4) ∣ f4 y' - f4 v') ↔ ((2 : ZMod 4) ∣ f4 y - f4 u) := by
        rw [htrans_mod2 _ _ _ hyy']
        have haux : ∀ A B C : ZMod 4, (2 : ZMod 4) ∣ B - C → ((2 : ZMod 4) ∣ A - B ↔ (2 : ZMod 4) ∣ A - C) := by decide
        exact haux _ _ _ hv'u
      rw [h1, h2]; exact hflip_mod2 _ _ _ _ hxy_u huv_u
    · have hx'y : (2 : ZMod 4) ∣ f4 x' - f4 y := h2_eq_iff _ _ (by rw [h4_x', c1, c2]; ring)
      have hc2_neg : f4 b₁ * f4 a₂ - f4 a₁ * f4 b₂ = 2 := by
        have haux : ∀ z : ZMod 4, z = 2 → -z = 2 := by decide
        have hneg := haux _ c2
        linear_combination hneg
      have hy'x : (2 : ZMod 4) ∣ f4 y' - f4 x := h2_eq_iff _ _ (by rw [h4_y', c1, hc2_neg]; ring)
      have hu'u : (2 : ZMod 4) ∣ f4 u' - f4 u := h2_eq_iff _ _ (by rw [h4_u', c3, c4]; ring)
      have hv'v : (2 : ZMod 4) ∣ f4 v' - f4 v := h2_eq_iff _ _ (by rw [h4_v', c3, show -(f4 b₁ * f4 a₂) - f4 a₁ * f4 b₂ = 0 by linear_combination c4]; ring)
      have h1 : ((2 : ZMod 4) ∣ f4 x' - f4 u') ↔ ((2 : ZMod 4) ∣ f4 y - f4 u) := by
        rw [htrans_mod2 _ _ _ hx'y]
        have haux : ∀ A B C : ZMod 4, (2 : ZMod 4) ∣ B - C → ((2 : ZMod 4) ∣ A - B ↔ (2 : ZMod 4) ∣ A - C) := by decide
        exact haux _ _ _ hu'u
      have h2 : ((2 : ZMod 4) ∣ f4 y' - f4 v') ↔ ((2 : ZMod 4) ∣ f4 x - f4 v) := by
        rw [htrans_mod2 _ _ _ hy'x]
        have haux : ∀ A B C : ZMod 4, (2 : ZMod 4) ∣ B - C → ((2 : ZMod 4) ∣ A - B ↔ (2 : ZMod 4) ∣ A - C) := by decide
        exact haux _ _ _ hv'v
      rw [h1, h2, and_comm]; exact hflip_mod2 _ _ _ _ hxy_u huv_u
  all_goals
    -- Case `P₀ = 8` or `P₀ = -8` (`d₀ % 4 = 2`): reduce to `ZMod 8`!
    have hd₀_2 : d₀ % 4 = 2 := by
      have h2d₀ : (2 : ℤ) ∣ d₀ := by obtain ⟨q, hq⟩ := hP₀_dvd_D; omega
      rcases hd₀_mod4 with h2 | h3
      · exact h2
      · exfalso; obtain ⟨q, hq⟩ := h2d₀; omega
    let f8 : ZMod 16 →+* ZMod 8 := ZMod.castHom (by norm_num) (ZMod 8)
    have hd₀_f8 : f8 (d₀ : ZMod 16) = 2 ∨ f8 (d₀ : ZMod 16) = 6 := by
      have : d₀ % 8 = 2 ∨ d₀ % 8 = 6 := by omega
      rcases this with h | h
      · left; have : (d₀ : ZMod 8) = ((2 : ℤ) : ZMod 8) := by rw [ZMod.intCast_eq_intCast_iff, Int.ModEq]; omega
        simpa [f8] using this
      · right; have : (d₀ : ZMod 8) = ((6 : ℤ) : ZMod 8) := by rw [ZMod.intCast_eq_intCast_iff, Int.ModEq]; omega
        simpa [f8] using this
    -- Show `f8 x, f8 u, f8 x', f8 u'` are units (odd) and `f8 y ≡ f8 v (mod 2)`, `f8 y' ≡ f8 v' (mod 2)`!
    have hunit_x : ∀ (X Y : ZMod 16), IsUnit (X ^ 2 - (d₀ : ZMod 16) * Y ^ 2) → IsUnit (f8 X) := by
      intro X Y hU
      have h1 := hU.map f8
      simp only [map_sub, map_mul, map_pow] at h1
      have haux2 : ∀ a b : ZMod 8, IsUnit (a ^ 2 - 2 * b) → IsUnit a := by decide
      have haux6 : ∀ a b : ZMod 8, IsUnit (a ^ 2 - 6 * b) → IsUnit a := by decide
      rcases hd₀_f8 with hd | hd
      · rw [hd] at h1; exact haux2 _ _ h1
      · rw [hd] at h1; exact haux6 _ _ h1
    have hx_u : IsUnit (f8 x) := hunit_x x y hdet_U1_unit
    have hu_u : IsUnit (f8 u) := hunit_x u v hdet_U2_unit
    have hx'_u : IsUnit (f8 x') := hunit_x x' y' hdet_U1'_unit
    have hu'_u : IsUnit (f8 u') := hunit_x u' v' hdet_U2'_unit
    have hyv_mod2 : ∀ {a b : Bool} {v₁ v₂ : B11} (hv₁ : v₁ ∈ bimod11 a b) (hv₂ : v₂ ∈ bimod11 a b)
        (hv₂j : v₂ * j11 ∈ bimod11 a b)
        (Pa Pb : (Matrix (Fin 2) (Fin 2) (ZMod 16))ˣ)
        (hn1 : nrd v₁ = nrdScale11 a b * (n₁ : ℚ)) (hn2 : nrd v₂ = nrdScale11 a b * (n₂ : ℚ))
        {X Y U V : ZMod 16}
        (hd1 : (Pa.1 * mu11_16 a b v₁ hv₁ * Pb.inv).det = X ^ 2 - (d₀ : ZMod 16) * Y ^ 2)
        (hd2 : (Pa.1 * mu11_16 a b (v₂ * j11) hv₂j * Pb.inv).det = -(U ^ 2 - (d₀ : ZMod 16) * V ^ 2))
        (hXu : IsUnit (f8 X)) (hUu : IsUnit (f8 U)),
        (2 : ZMod 8) ∣ f8 Y - f8 V := by
      intro a b v₁ v₂ hv₁ hv₂ hv₂j Pa Pb hn1 hn2 X Y U V hd1 hd2 hXu hUu
      have hn2j : nrd (v₂ * j11) = nrdScale11 a b * ((11 * n₂ : ℕ) : ℚ) := by
        rw [nrd_mul_B11, hn2, nrd_j11]; push_cast; ring
      have h8_mn : (8 : ZMod 16) ∣ (n₁ : ZMod 16) + 11 * (n₂ : ZMod 16) := by
        have hP_mn : 8 ∣ m * D.natAbs := dvd_mul_of_dvd_right (Int.natAbs_dvd_natAbs.mpr hP₀_dvd_D) m
        rw [← hsum] at hP_mn; obtain ⟨q, hq⟩ := hP_mn
        refine ⟨(q : ZMod 16), ?_⟩
        have : ((n₁ + 11 * n₂ : ℕ) : ZMod 16) = ((8 * q : ℕ) : ZMod 16) := by rw [hq]
        simpa using this
      have hsum8 : f8 X ^ 2 - f8 (d₀ : ZMod 16) * f8 Y ^ 2 = f8 U ^ 2 - f8 (d₀ : ZMod 16) * f8 V ^ 2 := by
        have h1 : (X ^ 2 - (d₀ : ZMod 16) * Y ^ 2) - (U ^ 2 - (d₀ : ZMod 16) * V ^ 2) =
            Pa.1.det * uScale11_16 a b * Pb.inv.det * ((n₁ : ZMod 16) + 11 * (n₂ : ZMod 16)) := by
          have hA : X ^ 2 - (d₀ : ZMod 16) * Y ^ 2 = Pa.1.det * uScale11_16 a b * Pb.inv.det * (n₁ : ZMod 16) := by
            rw [← hd1]; simp only [Matrix.det_mul, det_mu11_16 a b hv₁ hn1]; ring
          have hB : -(U ^ 2 - (d₀ : ZMod 16) * V ^ 2) = Pa.1.det * uScale11_16 a b * Pb.inv.det * (11 * (n₂ : ZMod 16)) := by
            rw [← hd2]; simp only [Matrix.det_mul, det_mu11_16 a b hv₂j hn2j, Nat.cast_mul, Nat.cast_ofNat]; ring
          linear_combination hA + hB
        obtain ⟨q, hq⟩ := h8_mn
        rw [hq] at h1
        have h2 := congrArg f8 h1
        simp only [map_sub, map_mul, map_pow] at h2
        have h80 : f8 (8 : ZMod 16) = 0 := rfl
        rw [h80, zero_mul, mul_zero] at h2
        exact sub_eq_zero.mp h2
      have hsq1 : ∀ t : ZMod 8, IsUnit t → t ^ 2 = 1 := by decide
      rw [hsq1 _ hXu, hsq1 _ hUu] at hsum8
      have hdiff : f8 (d₀ : ZMod 16) * (f8 Y ^ 2 - f8 V ^ 2) = 0 := by linear_combination -hsum8
      have haux2 : ∀ y' v' : ZMod 8, 2 * (y' ^ 2 - v' ^ 2) = 0 → (2 : ZMod 8) ∣ y' - v' := by decide
      have haux6 : ∀ y' v' : ZMod 8, 6 * (y' ^ 2 - v' ^ 2) = 0 → (2 : ZMod 8) ∣ y' - v' := by decide
      rcases hd₀_f8 with hd | hd
      · rw [hd] at hdiff; exact haux2 _ _ hdiff
      · rw [hd] at hdiff; exact haux6 _ _ hdiff
    have hyv2 : (2 : ZMod 8) ∣ f8 y - f8 v :=
      hyv_mod2 hu₁ hu₂ hu₂j P₁ P₂ hn₁ hn₂
        (by change U₁.det = _; simp only [Matrix.det_fin_two, hU₁_10, hU₁_11, x, y]; ring)
        (by change U₂.det = _; simp only [Matrix.det_fin_two, hU₂_10, hU₂_11, u, v]; ring) hx_u hu_u
    have hyv'2 : (2 : ZMod 8) ∣ f8 y' - f8 v' :=
      hyv_mod2 hu₁' hu₂' hu₂'j P₁' P₂' hn₁' hn₂'
        (by change U₁'.det = _; simp only [Matrix.det_fin_two, hU₁'_10, hU₁'_11, x', y']; ring)
        (by change U₂'.det = _; simp only [Matrix.det_fin_two, hU₂'_10, hU₂'_11, u', v']; ring) hx'_u hu'_u
    -- Gluing mod 8 is equivalent to `4 ∣ f8 X - f8 U`!
    have h8_iff : ∀ (X Y U V : ZMod 16), IsUnit (f8 X) → IsUnit (f8 U) → (2 : ZMod 8) ∣ f8 Y - f8 V →
        ((∀ r c : Fin 2, (8 : ZMod 16) ∣
          (!![2 * ((d₀ : ZMod 16) * (Y - V)), 2 * (X - U);
              2 * ((d₀ : ZMod 16) * (X + U)), 2 * ((d₀ : ZMod 16) * (Y + V))] : Matrix (Fin 2) (Fin 2) (ZMod 16)) r c) ↔
        (4 : ZMod 8) ∣ f8 X - f8 U) := by
      intro X Y U V hXu hUu hYV
      have h4_iff : ∀ a : ZMod 16, (8 : ZMod 16) ∣ 2 * a ↔ (4 : ZMod 8) ∣ f8 a := fun a ↦ by
        constructor
        · rintro ⟨q, hq⟩
          have h1 : (16 : ℤ) ∣ 2 * (a.val : ℤ) - 8 * q.val := by
            rw [show (16 : ℤ) = ((16 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hq]; ring
          have : a.val % 4 = 0 := by omega
          refine ⟨((a.val / 4 : ℕ) : ZMod 8), ?_⟩
          have hnat : a.val = 4 * (a.val / 4) := by omega
          have hcast : (a.val : ZMod 8) = 4 * ((a.val / 4 : ℕ) : ZMod 8) := by
            rw [← Nat.cast_ofNat (n := 4), ← Nat.cast_mul, ← hnat]
          simpa [f8] using hcast
        · rintro ⟨q, hq⟩
          have hmod0 : a.val % 4 = 0 := by
            have h1 : (a.val : ZMod 8) = 4 * q := by simpa [f8] using hq
            have h2 : (8 : ℤ) ∣ (a.val : ℤ) - 4 * q.val := by
              rw [show (8 : ℤ) = ((8 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp [h1]
            omega
          refine ⟨((a.val / 4 : ℕ) : ZMod 16), ?_⟩
          have hnat : a.val = 4 * (a.val / 4) := by omega
          have hcast : (a.val : ZMod 16) = 4 * ((a.val / 4 : ℕ) : ZMod 16) := by
            rw [← Nat.cast_ofNat (n := 4), ← Nat.cast_mul, ← hnat]
          rw [ZMod.natCast_zmod_val] at hcast
          conv_lhs => rw [hcast]
          ring
      constructor
      · intro h
        have h01 := h 0 1
        change (8 : ZMod 16) ∣ 2 * (X - U) at h01
        simpa [map_sub] using (h4_iff (X - U)).mp h01
      · intro hXU r c
        have h2d8 : (2 : ZMod 8) ∣ f8 (d₀ : ZMod 16) := by
          rcases hd₀_f8 with hd | hd
          · rw [hd]
          · rw [hd]; exact ⟨3, rfl⟩
        have h2xu : (2 : ZMod 8) ∣ f8 X + f8 U := by
          have haux : ∀ a b : ZMod 8, IsUnit a → IsUnit b → (2 : ZMod 8) ∣ a + b := by decide
          exact haux _ _ hXu hUu
        have h2yv_add : (2 : ZMod 8) ∣ f8 Y + f8 V := by
          rw [show f8 Y + f8 V = (f8 Y - f8 V) + 2 * f8 V by ring]; exact dvd_add hYV ⟨f8 V, rfl⟩
        fin_cases r <;> fin_cases c
        · change (8 : ZMod 16) ∣ 2 * ((d₀ : ZMod 16) * (Y - V))
          apply (h4_iff _).mpr; rw [map_mul, map_sub]
          obtain ⟨p1, hp1⟩ := h2d8; obtain ⟨p2, hp2⟩ := hYV
          exact ⟨p1 * p2, by rw [hp1, hp2]; ring⟩
        · change (8 : ZMod 16) ∣ 2 * (X - U)
          exact (h4_iff _).mpr (by simpa [map_sub] using hXU)
        · change (8 : ZMod 16) ∣ 2 * ((d₀ : ZMod 16) * (X + U))
          apply (h4_iff _).mpr; rw [map_mul, map_add]
          obtain ⟨p1, hp1⟩ := h2d8; obtain ⟨p2, hp2⟩ := h2xu
          exact ⟨p1 * p2, by rw [hp1, hp2]; ring⟩
        · change (8 : ZMod 16) ∣ 2 * ((d₀ : ZMod 16) * (Y + V))
          apply (h4_iff _).mpr; rw [map_mul, map_add]
          obtain ⟨p1, hp1⟩ := h2d8; obtain ⟨p2, hp2⟩ := h2yv_add
          exact ⟨p1 * p2, by rw [hp1, hp2]; ring⟩
    change (∀ r c : Fin 2, (8 : ZMod 16) ∣ _) ↔ ¬ (∀ r c : Fin 2, (8 : ZMod 16) ∣ _)
    rw [h8_iff x' y' u' v' hx'_u hu'_u hyv'2, h8_iff x y u v hx_u hu_u hyv2]
    -- Show `f8 a₁, f8 a₂` are even and `f8 b₁, f8 b₂` are units in `ZMod 8`!
    have hH_parity : ∀ (A B : ZMod 16) (w : (ZMod 16)ˣ), A ^ 2 - (d₀ : ZMod 16) * B ^ 2 = w.1 * 2 →
        (2 : ZMod 8) ∣ f8 A ∧ IsUnit (f8 B) := by
      intro A B w hw
      have h1 := congrArg f8 hw
      simp only [map_sub, map_mul, map_pow, map_ofNat] at h1
      have hw8 : IsUnit (f8 w.1) := isUnit_iff_exists_inv.mpr ⟨f8 w.inv, by rw [← map_mul, w.val_inv, map_one]⟩
      have haux2 : ∀ a b u : ZMod 8, IsUnit u → a ^ 2 - 2 * b ^ 2 = u * 2 → (2 : ZMod 8) ∣ a ∧ IsUnit b := by decide
      have haux6 : ∀ a b u : ZMod 8, IsUnit u → a ^ 2 - 6 * b ^ 2 = u * 2 → (2 : ZMod 8) ∣ a ∧ IsUnit b := by decide
      rcases hd₀_f8 with hd | hd
      · rw [hd] at h1; exact haux2 _ _ _ hw8 h1
      · rw [hd] at h1; exact haux6 _ _ _ hw8 h1
    obtain ⟨ha₁_ev, hb₁_u⟩ := hH_parity a₁ b₁ w₁ hdet_H1
    obtain ⟨ha₂_ev, hb₂_u⟩ := hH_parity a₂ b₂ w₂ hdet_H2
    -- THE 4-LINE POLYNOMIAL IDENTITY IN `ZMod 8`!
    have hkey8 : (f8 a₂ ^ 2 - f8 (d₀ : ZMod 16) * f8 b₂ ^ 2) * (f8 x' + f8 u') =
        -(f8 (d₀ : ZMod 16) * f8 b₁ * f8 b₂) * (f8 x - f8 u) := by
      have e10 := congrArg f8 heq1_0; have e11 := congrArg f8 heq1_1
      have e20 := congrArg f8 heq2_0; have e21 := congrArg f8 heq2_1
      simp only [map_add, map_sub, map_mul] at e10 e11 e20 e21
      have hpoly : (f8 a₂ ^ 2 - f8 (d₀ : ZMod 16) * f8 b₂ ^ 2) * (f8 x' + f8 u') =
          f8 a₁ * f8 a₂ * (f8 x + f8 u) - f8 (d₀ : ZMod 16) * f8 b₁ * f8 b₂ * (f8 x - f8 u) +
          f8 (d₀ : ZMod 16) * f8 b₁ * f8 a₂ * (f8 y - f8 v) -
          f8 (d₀ : ZMod 16) * f8 a₁ * f8 b₂ * (f8 y + f8 v) := by
        linear_combination f8 a₂ * e10 - f8 (d₀ : ZMod 16) * f8 b₂ * e11 +
          f8 a₂ * e20 - f8 (d₀ : ZMod 16) * f8 b₂ * e21
      -- Every term except `-d₀ b₁ b₂ (x - u)` is `0` in `ZMod 8`!
      have h2d8 : (2 : ZMod 8) ∣ f8 (d₀ : ZMod 16) := by
        rcases hd₀_f8 with hd | hd
        · rw [hd]
        · rw [hd]; exact ⟨3, rfl⟩
      have h2xu : (2 : ZMod 8) ∣ f8 x + f8 u := by
        have haux : ∀ a b : ZMod 8, IsUnit a → IsUnit b → (2 : ZMod 8) ∣ a + b := by decide
        exact haux _ _ hx_u hu_u
      have h2yv_add : (2 : ZMod 8) ∣ f8 y + f8 v := by
        rw [show f8 y + f8 v = (f8 y - f8 v) + 2 * f8 v by ring]; exact dvd_add hyv2 ⟨f8 v, rfl⟩
      have ht1 : f8 a₁ * f8 a₂ * (f8 x + f8 u) = 0 := by
        obtain ⟨p1, hp1⟩ := ha₁_ev; obtain ⟨p2, hp2⟩ := ha₂_ev; obtain ⟨p3, hp3⟩ := h2xu
        rw [hp1, hp2, hp3]; have h8 : (8 : ZMod 8) = 0 := rfl; linear_combination (p1 * p2 * p3) * h8
      have ht3 : f8 (d₀ : ZMod 16) * f8 b₁ * f8 a₂ * (f8 y - f8 v) = 0 := by
        obtain ⟨p1, hp1⟩ := h2d8; obtain ⟨p2, hp2⟩ := ha₂_ev; obtain ⟨p3, hp3⟩ := hyv2
        rw [hp1, hp2, hp3]; have h8 : (8 : ZMod 8) = 0 := rfl; linear_combination (p1 * f8 b₁ * p2 * p3) * h8
      have ht4 : f8 (d₀ : ZMod 16) * f8 a₁ * f8 b₂ * (f8 y + f8 v) = 0 := by
        obtain ⟨p1, hp1⟩ := h2d8; obtain ⟨p2, hp2⟩ := ha₁_ev; obtain ⟨p3, hp3⟩ := h2yv_add
        rw [hp1, hp2, hp3]; have h8 : (8 : ZMod 8) = 0 := rfl; linear_combination (p1 * p2 * f8 b₂ * p3) * h8
      rw [hpoly, ht1, ht3, ht4]; ring
    -- Both `f8 a₂^2 - f8 d₀ * f8 b₂^2` and `-(f8 d₀ * f8 b₁ * f8 b₂)` are `2 * (unit)` in `ZMod 8`!
    have hcoeff_L : ∃ uL : ZMod 8, IsUnit uL ∧ f8 a₂ ^ 2 - f8 (d₀ : ZMod 16) * f8 b₂ ^ 2 = 2 * uL := by
      refine ⟨f8 w₂.1, isUnit_iff_exists_inv.mpr ⟨f8 w₂.inv, by rw [← map_mul, w₂.val_inv, map_one]⟩, ?_⟩
      have h1 := congrArg f8 hdet_H2; simp only [map_sub, map_mul, map_pow, map_ofNat] at h1
      rw [h1, mul_comm]
    have hcoeff_R : ∃ uR : ZMod 8, IsUnit uR ∧ -(f8 (d₀ : ZMod 16) * f8 b₁ * f8 b₂) = 2 * uR := by
      rcases hd₀_f8 with hd | hd
      · refine ⟨-(f8 b₁ * f8 b₂), (hb₁_u.mul hb₂_u).neg, ?_⟩; rw [hd]; ring
      · refine ⟨-(3 * f8 b₁ * f8 b₂), (((by decide : IsUnit (3 : ZMod 8)).mul hb₁_u).mul hb₂_u).neg, ?_⟩
        rw [hd]; ring
    obtain ⟨uL, huL, hL⟩ := hcoeff_L
    obtain ⟨uR, huR, hR⟩ := hcoeff_R
    rw [hL, hR] at hkey8
    have h4_plus_iff : (4 : ZMod 8) ∣ f8 x' + f8 u' ↔ (4 : ZMod 8) ∣ f8 x - f8 u := by
      have haux : ∀ u1 u2 a b : ZMod 8, IsUnit u1 → IsUnit u2 → 2 * u1 * a = 2 * u2 * b →
          ((4 : ZMod 8) ∣ a ↔ (4 : ZMod 8) ∣ b) := by decide
      exact haux uL uR (f8 x' + f8 u') (f8 x - f8 u) huL huR hkey8
    have hflip_odd : ∀ a b : ZMod 8, IsUnit a → IsUnit b →
        ((4 : ZMod 8) ∣ a - b ↔ ¬ (4 : ZMod 8) ∣ a + b) := by decide
    rw [hflip_odd (f8 x') (f8 u') hx'_u hu'_u, h4_plus_iff]

open Classical in
/-- The 2-torsion subgroup of `Cl(K)` has cardinality `2^(t - 1)` where `t = (primeDiscrsOf hD_fund).card`. -/
private lemma card_clK_two_torsion_11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))] :
    (Finset.univ.filter (fun g : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ↦ g * g = 1)).card =
      2 ^ ((GrossGenus.primeDiscrsOf hD_fund).card - 1) := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two (D : ℚ) 0
  have : NumberField.IsTotallyComplex K :=
    QuadraticAlgebra.isTotallyComplex_iff.mpr (Int.cast_lt_zero.mpr hD_neg)
  have : Fact (¬ IsSquare D) := ⟨fun ⟨r, hr⟩ ↦ by
    have : 0 ≤ r * r := mul_self_nonneg r
    omega⟩
  obtain ⟨θ, d, hmin, hgen, hsf⟩ :=
    NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top (K := K) hK
  have hprod : ∏ P ∈ GrossGenus.primeDiscrsOf hD_fund, P = TauCeti.Multiquadratic.fundamentalDiscriminant d := by
    rw [GrossGenus.primeDiscrsOf_prod hD_fund]
    have h1 : NumberField.discr K = D :=
      QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hD_fund
    have h2 : NumberField.discr K = TauCeti.Multiquadratic.fundamentalDiscriminant d :=
      TauCeti.Multiquadratic.discr_eq_fundamentalDiscriminant hmin hgen hsf
    exact h1.symm.trans h2
  have hcard := TauCeti.Multiquadratic.card_genusFiber_mul_two_pow hmin hgen hsf
    (fun _ hP ↦ GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP) hprod
    (0 : NumberField.NarrowClassGroup.ElementaryTwoQuotient K)
  set G := ClassGroup (𝓞 K)
  let e : NumberField.NarrowClassGroup K ≃* G := NumberField.NarrowClassGroup.toClassGroupEquiv
  have hcardG : Nat.card (NumberField.NarrowClassGroup K) = Fintype.card G := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
  let sqHom : G →* G :=
    { toFun := fun g ↦ g * g
      map_one' := mul_one 1
      map_mul' := fun x y ↦ mul_mul_mul_comm x y x y }
  have hcard_sq : Nat.card {A : NumberField.NarrowClassGroup K //
      TauCeti.elementaryTwoQuotientMk A = 0} = Fintype.card sqHom.range := by
    have heq : {A : NumberField.NarrowClassGroup K // TauCeti.elementaryTwoQuotientMk A = 0} ≃
        sqHom.range :=
      { toFun := fun ⟨A, hA⟩ ↦
          ⟨e A, by
            rw [TauCeti.elementaryTwoQuotientMk_eq_zero_iff] at hA
            obtain ⟨B, hB⟩ := hA
            exact ⟨e B, by show e B * e B = e A; rw [← map_mul, ← hB]⟩⟩
        invFun := fun ⟨g, hg⟩ ↦
          ⟨e.symm g, by
            rw [TauCeti.elementaryTwoQuotientMk_eq_zero_iff]
            obtain ⟨x, hx⟩ := hg
            exact ⟨e.symm x, by show e.symm g = e.symm x * e.symm x; rw [← map_mul]; exact congrArg e.symm hx.symm⟩⟩
        left_inv := fun ⟨A, _⟩ ↦ Subtype.ext (e.symm_apply_apply A)
        right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (e.apply_symm_apply g) }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card]
  rw [hcardG, hcard_sq] at hcard
  have hker_mul : Fintype.card sqHom.range * Fintype.card sqHom.ker = Fintype.card G := by
    have hq := Fintype.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
    rw [← hq, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      mul_comm, ← Subgroup.index_eq_card]
    exact Subgroup.card_mul_index sqHom.ker
  have hrange_pos : 0 < Fintype.card sqHom.range := Fintype.card_pos_iff.mpr ⟨⟨1, 1, mul_one 1⟩⟩
  have hker_eq : Fintype.card sqHom.ker = 2 ^ ((GrossGenus.primeDiscrsOf hD_fund).card - 1) :=
    mul_left_cancel₀ hrange_pos.ne' (hker_mul.trans hcard.symm)
  have hfilt_eq : (Finset.univ.filter (fun g : G ↦ g * g = 1)).card = Fintype.card sqHom.ker := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨g, hg⟩ ↦ ⟨g, (Finset.mem_filter.mp hg).2⟩
        invFun := fun ⟨g, hg⟩ ↦ ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hfilt_eq, hker_eq]

set_option maxHeartbeats 2400000 in
open Classical in
/-- For each interior `n₁` (with `1 ≤ n₁ ≤ m * |D| - 1` and `11 ∣ m * |D| - n₁`), the double sum
over `X11Pos × X11Pos` of `(GluingSet11 ...).ncard` equals the genus-theory class-pair sum! -/
private lemma interior_sum_11_eq_classPairs {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1)
    [Fintype (X11Pos hD_neg hD_fund hχ11)]
    {m n₁ : ℕ} (_hm : 0 < m)
    (hn₁ : n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ 11 ∣ m * D.natAbs - n₁)) :
    let K := QuadraticAlgebra ℚ (D : ℚ) 0
    let C_W := CW11 hD_neg hD_fund hχ11
    let n₂ := (m * D.natAbs - n₁) / 11
    let T := (GrossGenus.primeDiscrsOf hD_fund).filter (fun P ↦ GrossTraceLocal.primeOfPrimeDiscr P ∣ n₁)
    (2 / (Nat.card (𝓞 K)ˣ : ℂ) ^ 2) *
      ∑ x₁ : X11Pos hD_neg hD_fund hχ11, ∑ x₂ : X11Pos hD_neg hD_fund hχ11,
        ((GluingSet11 x₁.1.out.2 x₂.1.out.2 n₁ n₂).ncard : ℂ) =
      (2 : ℂ) ^ T.card *
        ∑ C₁ : ClassGroup (𝓞 K), ∑ C₂ : ClassGroup (𝓞 K),
          (if IsSquare (C₁ * C₂ * C_W) then
            (GrossGenus.idealClassCount C₁ n₁ : ℂ) * (GrossGenus.idealClassCount C₂ n₂ : ℂ)
          else 0) := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let C_W := CW11 hD_neg hD_fund hχ11
  set n₂ := (m * D.natAbs - n₁) / 11
  set T := (GrossGenus.primeDiscrsOf hD_fund).filter (fun P ↦ GrossTraceLocal.primeOfPrimeDiscr P ∣ n₁)
  have hn₁_Icc := (Finset.mem_filter.mp hn₁).1
  have hn₁_div := (Finset.mem_filter.mp hn₁).2
  have hn₁_pos : 0 < n₁ := by have := (Finset.mem_Icc.mp hn₁_Icc).1; omega
  have hD_pos : 0 < D.natAbs := Int.natAbs_pos.mpr hD_neg.ne
  have hmD_pos : 0 < m * D.natAbs := Nat.mul_pos _hm hD_pos
  have hn₁_lt : n₁ < m * D.natAbs := by have := (Finset.mem_Icc.mp hn₁_Icc).2; omega
  have hn₁_sum : n₁ + 11 * n₂ = m * D.natAbs := by
    have h1 : 11 * n₂ = m * D.natAbs - n₁ := Nat.mul_div_cancel' hn₁_div
    omega
  have hn₂_pos : 0 < n₂ := by
    by_contra h0; push Not at h0; have : n₂ = 0 := by omega
    rw [this, mul_zero, add_zero] at hn₁_sum; omega
  let e := clK_equiv_X11Pos hD_neg hD_fund hχ11
  set G2 : Finset (ClassGroup (𝓞 K)) := Finset.univ.filter (fun g ↦ g * g = 1)
  have hG2_card : G2.card = 2 ^ ((GrossGenus.primeDiscrsOf hD_fund).card - 1) :=
    card_clK_two_torsion_11 hD_neg hD_fund
  have hwK_pos : 0 < Nat.card (𝓞 K)ˣ := by
    dsimp only [K]
    have := GrossGenus.card_units_O_D hD_neg hD_fund; split_ifs at this <;> omega
  have hwK_ne : (Nat.card (𝓞 K)ˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hwK_pos.ne'
  -- Reindex `(x₁, x₂) ∈ X11Pos × X11Pos` as `(A, B) ∈ Cl(K) × Cl(K)` and fiber by `(C₁, C₂) = (B⁻¹ * A, A * B * C_W⁻¹)`!
  -- Then `C₁ * C₂ * C_W = (B⁻¹ * A) * (A * B * C_W⁻¹) * C_W = A²` is ALWAYS a square!
  -- And the fiber over `(C₁, C₂)` with `C₁ * C₂ * C_W = A₀²` is `{(g * A₀, g * B₀) | g ∈ G2}` where `B₀ = A₀ * C₁⁻¹`!
  have hsum_reidx :
      ∑ x₁ : X11Pos hD_neg hD_fund hχ11, ∑ x₂ : X11Pos hD_neg hD_fund hχ11,
        ((GluingSet11 x₁.1.out.2 x₂.1.out.2 n₁ n₂).ncard : ℂ) =
      ∑ C₁ : ClassGroup (𝓞 K), ∑ C₂ : ClassGroup (𝓞 K),
        ∑ p ∈ Finset.univ.filter (fun p : ClassGroup (𝓞 K) × ClassGroup (𝓞 K) ↦
            p.2⁻¹ * p.1 = C₁ ∧ p.1 * p.2 * C_W⁻¹ = C₂),
          ((GluingSet11 (e p.1).1.out.2 (e p.2).1.out.2 n₁ n₂).ncard : ℂ) := by
    rw [← Equiv.sum_comp e]
    simp_rw [← Equiv.sum_comp e]
    rw [← Fintype.sum_prod_type']
    rw [← Finset.sum_product']
    symm
    simp only [← Prod.mk.injEq]
    exact Finset.sum_fiberwise_of_maps_to
      (f := fun p : ClassGroup (𝓞 K) × ClassGroup (𝓞 K) ↦
        ((GluingSet11 (e p.1).1.out.2 (e p.2).1.out.2 n₁ n₂).ncard : ℂ))
      (g := fun p : ClassGroup (𝓞 K) × ClassGroup (𝓞 K) ↦
        (p.2⁻¹ * p.1, p.1 * p.2 * C_W⁻¹))
      (fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
  dsimp only
  rw [hsum_reidx, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun C₁ _ ↦ Finset.sum_congr rfl fun C₂ _ ↦ ?_
  set fib := Finset.univ.filter (fun p : ClassGroup (𝓞 K) × ClassGroup (𝓞 K) ↦
    p.2⁻¹ * p.1 = C₁ ∧ p.1 * p.2 * C_W⁻¹ = C₂)
  by_cases hsq : IsSquare (C₁ * C₂ * C_W)
  · rw [ite_eq_left hsq]
    obtain ⟨A₀, hA₀⟩ := hsq
    set B₀ := A₀ * C₁⁻¹
    -- `fib = G2.image (fun g ↦ (g * A₀, g * B₀))` (injective)!
    have hfib_eq : fib = G2.image (fun g ↦ (g * A₀, g * B₀)) := by
      ext ⟨A, B⟩
      simp only [fib, G2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨A * A₀⁻¹, ?_, by rw [mul_assoc, inv_mul_cancel, mul_one], ?_⟩
        · have hA2 : A * A = A₀ * A₀ := by
            calc A * A = (B⁻¹ * A) * (A * B * C_W⁻¹) * C_W := by
                  rw [mul_assoc (B⁻¹ * A), mul_assoc (A * B), inv_mul_cancel, mul_one,
                    mul_comm A B, ← mul_assoc (B⁻¹ * A), mul_comm B⁻¹ A, mul_assoc A B⁻¹ B, inv_mul_cancel, mul_one]
              _ = C₁ * C₂ * C_W := by rw [h1, h2]
              _ = A₀ * A₀ := hA₀
          calc (A * A₀⁻¹) * (A * A₀⁻¹) = (A * A) * (A₀ * A₀)⁻¹ := by
                rw [mul_inv, mul_mul_mul_comm]
            _ = (A₀ * A₀) * (A₀ * A₀)⁻¹ := by rw [hA2]
            _ = 1 := mul_inv_cancel _
        · dsimp only [B₀]; rw [← h1, mul_inv, inv_inv, mul_assoc A A₀⁻¹, ← mul_assoc A₀⁻¹ A₀,
            inv_mul_cancel, one_mul, mul_comm B A⁻¹, ← mul_assoc A A⁻¹, mul_inv_cancel, one_mul]
      · rintro ⟨g, hg2, rfl, rfl⟩
        refine ⟨?_, ?_⟩
        · simp only [B₀, mul_inv, inv_inv]
          rw [mul_mul_mul_comm g⁻¹ (A₀⁻¹ * C₁) g A₀, inv_mul_cancel, one_mul,
            mul_comm A₀⁻¹ C₁, mul_assoc, inv_mul_cancel, mul_one]
        · calc g * A₀ * (g * B₀) * C_W⁻¹
              = (g * g) * (A₀ * A₀) * C₁⁻¹ * C_W⁻¹ := by
                simp only [B₀]; rw [mul_mul_mul_comm g A₀ g (A₀ * C₁⁻¹), ← mul_assoc A₀ A₀, ← mul_assoc]
            _ = 1 * (C₁ * C₂ * C_W) * C₁⁻¹ * C_W⁻¹ := by rw [hg2, ← hA₀]
            _ = C₂ := by
                rw [one_mul, mul_right_comm (C₁ * C₂) C_W C₁⁻¹,
                  mul_assoc, mul_inv_cancel, mul_one, mul_comm C₁ C₂, mul_assoc, mul_inv_cancel, mul_one]
    rw [hfib_eq, Finset.sum_image (fun g₁ _ g₂ _ h ↦ mul_right_cancel (Prod.mk.inj h).2)]
    -- Now prove the key fiber-counting identity:
    -- `∑ g ∈ G2, (GluingSet11 (e (g * A₀)) (e (g * B₀)) n₁ n₂).ncard = 2^(|T| - |S|) * |G2| * w_K² * idealClassCount C₁ n₁ * idealClassCount C₂ n₂`!
    -- Wait: define `Uset g` = pairs `(u₁, u₂)` of intertwiners at `(e (g * A₀), e (g * B₀))`,
    -- and `All = Σ g : ↥G2, ↥(Uset g)`!
    let Uset (g : ClassGroup (𝓞 K)) : Set (B11 × B11) :=
      { p | p.1 ∈ bimod11 (e (g * A₀)).1.out.1 (e (g * B₀)).1.out.1 ∧
            p.2 ∈ bimod11 (e (g * A₀)).1.out.1 (e (g * B₀)).1.out.1 ∧
            (e (g * A₀)).1.out.2.1 ⟨0, 1⟩ * p.1 = p.1 * (e (g * B₀)).1.out.2.1 ⟨0, 1⟩ ∧
            (e (g * A₀)).1.out.2.1 ⟨0, 1⟩ * (p.2 * j11) = -(p.2 * j11) * (e (g * B₀)).1.out.2.1 ⟨0, 1⟩ ∧
            nrd p.1 = nrdScale11 (e (g * A₀)).1.out.1 (e (g * B₀)).1.out.1 * (n₁ : ℚ) ∧
            nrd p.2 = nrdScale11 (e (g * A₀)).1.out.1 (e (g * B₀)).1.out.1 * (n₂ : ℚ) }
    have hUset_fin : ∀ g, (Uset g).Finite := fun g ↦
      ((bimod11_shell_finite _ _ n₁).prod (bimod11_shell_finite _ _ n₂)).subset fun p hp ↦
        ⟨⟨hp.1, hp.2.2.2.2.1⟩, ⟨hp.2.1, hp.2.2.2.2.2⟩⟩
    have hUset_card : ∀ g ∈ G2, (Uset g).ncard =
        (Nat.card (𝓞 K)ˣ) ^ 2 * GrossGenus.idealClassCount C₁ n₁ * GrossGenus.idealClassCount C₂ n₂ := by
      intro g hg
      have hg2 : g * g = 1 := (Finset.mem_filter.mp hg).2
      -- `Uset g` is the product of the `u₁`-intertwiner set and the `u₂`-intertwiner set!
      set x₁ := (e (g * A₀)).1
      set x₂ := (e (g * B₀)).1
      have hU_prod : Uset g =
          {u₁ ∈ (bimod11 x₁.out.1 x₂.out.1 : Set B11) |
            x₁.out.2.1 ⟨0, 1⟩ * u₁ = u₁ * x₂.out.2.1 ⟨0, 1⟩ ∧
            nrd u₁ = nrdScale11 x₁.out.1 x₂.out.1 * (n₁ : ℚ)} ×ˢ
          {u₂ ∈ (bimod11 x₁.out.1 x₂.out.1 : Set B11) |
            x₁.out.2.1 ⟨0, 1⟩ * (u₂ * j11) = -(u₂ * j11) * x₂.out.2.1 ⟨0, 1⟩ ∧
            nrd u₂ = nrdScale11 x₁.out.1 x₂.out.1 * (n₂ : ℚ)} := by
        ext ⟨u₁, u₂⟩; simp only [Uset, Set.mem_ofPred_eq, Set.mem_prod]; tauto
      rw [hU_prod, Set.ncard_prod]
      -- First factor: `card_intertwining_11_eq` with `C = C₁⁻¹`:
      have hC1 : clKAct11 hD_neg hD_fund C₁⁻¹ (⟦⟨x₁.out.1, x₁.out.2⟩⟧ : X11 D) = ⟦⟨x₂.out.1, x₂.out.2⟩⟧ := by
        rw [show (⟨x₁.out.1, x₁.out.2⟩ : Σ b, Emb11 D b) = x₁.out from rfl,
          show (⟨x₂.out.1, x₂.out.2⟩ : Σ b, Emb11 D b) = x₂.out from rfl,
          Quotient.out_eq, Quotient.out_eq]
        change clKAct11 hD_neg hD_fund C₁⁻¹ (clKAct11 hD_neg hD_fund (g * A₀) (baseX11 hD_neg hD_fund hχ11)) =
          clKAct11 hD_neg hD_fund (g * B₀) (baseX11 hD_neg hD_fund hχ11)
        rw [← clKAct11_mul]; congr 1; simp only [B₀, mul_assoc]
      have hcard1 := card_intertwining_11_eq hD_neg hD_fund C₁⁻¹ hC1 hn₁_pos
      rw [inv_inv] at hcard1
      -- Second factor: `u₂ * j11` anti-intertwines `(x₁, x₂)` ↔ `u₂` intertwines `(x₁, tau11 (conjX11 x₂))`!
      let φ₂W : Emb11 D x₂.out.1 :=
        ⟨j11Conj.toAlgHom.comp (x₂.out.2.1.comp (conjK D)), by
          have hconj_ω : conjK D (omegaD D) = ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) - omegaD D := by
            ext <;> simp [conjK, omegaD]; ring
          change j11Conj (x₂.out.2.1 (conjK D (omegaD D))) ∈ O11 x₂.out.1
          rw [hconj_ω, map_sub]
          have hD_map : x₂.out.2.1 ((D : ℚ) : QuadraticAlgebra ℚ (D : ℚ) 0) = (D : B11) := by
            change x₂.out.2.1 (algebraMap ℚ _ (D : ℚ)) = (D : B11)
            rw [AlgHom.commutes]; ext <;> simp
          rw [hD_map]
          have hsub : (D : B11) - x₂.out.2.1 (omegaD D) ∈ O11 x₂.out.1 :=
            (O11 x₂.out.1).sub_mem (intCast_mem (O11 x₂.out.1) D) x₂.out.2.2
          have hj11 : ∀ (b : Bool) {y : B11}, y ∈ O11 b → j11Conj y ∈ O11 b := fun b y hy ↦ by
            cases b
            · exact j11Conj_O1 hy
            · exact j11Conj_O2 hy
          exact hj11 x₂.out.1 hsub⟩
      have hset2 : {u₂ ∈ (bimod11 x₁.out.1 x₂.out.1 : Set B11) |
            x₁.out.2.1 ⟨0, 1⟩ * (u₂ * j11) = -(u₂ * j11) * x₂.out.2.1 ⟨0, 1⟩ ∧
            nrd u₂ = nrdScale11 x₁.out.1 x₂.out.1 * (n₂ : ℚ)} =
          {u₂ ∈ (bimod11 x₁.out.1 x₂.out.1 : Set B11) |
            x₁.out.2.1 ⟨0, 1⟩ * u₂ = u₂ * φ₂W.1 ⟨0, 1⟩ ∧
            nrd u₂ = nrdScale11 x₁.out.1 x₂.out.1 * (n₂ : ℚ)} := by
        ext u₂; simp only [Set.mem_ofPred_eq]
        have hφW_δ : φ₂W.1 ⟨0, 1⟩ = j11Conj (-x₂.out.2.1 ⟨0, 1⟩) := by
          show j11Conj (x₂.out.2.1 ⟨0, -1⟩) = j11Conj (-x₂.out.2.1 ⟨0, 1⟩)
          have hneg : (⟨0, -1⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) = -⟨0, 1⟩ := by ext <;> simp
          rw [hneg, map_neg]
        have hj_conj : ∀ y : B11, j11Conj y * j11 = j11 * y := fun y ↦ by
          change ((-1 / 11 : ℚ) • (j11 * y * j11)) * j11 = j11 * y
          rw [Algebra.smul_mul_assoc, mul_assoc (j11 * y), j11_sq]
          have h1 : (j11 * y) * (⟨-11, 0, 0, 0⟩ : B11) = (-11 : ℚ) • (j11 * y) := by ext <;> simp <;> ring
          rw [h1, smul_smul]; norm_num
        have hiff : x₁.out.2.1 ⟨0, 1⟩ * (u₂ * j11) = -(u₂ * j11) * x₂.out.2.1 ⟨0, 1⟩ ↔
            x₁.out.2.1 ⟨0, 1⟩ * u₂ = u₂ * φ₂W.1 ⟨0, 1⟩ := by
          rw [hφW_δ]
          constructor
          · intro h
            have h1 := congrArg (· * invB11 j11) h
            rw [← mul_assoc (x₁.out.2.1 ⟨0, 1⟩), mul_assoc (x₁.out.2.1 ⟨0, 1⟩ * u₂),
              mul_invB11 j11_ne_zero, mul_one] at h1
            rw [h1]
            have h2 : -(u₂ * j11) * x₂.out.2.1 ⟨0, 1⟩ * invB11 j11 =
                u₂ * (j11 * (-x₂.out.2.1 ⟨0, 1⟩) * invB11 j11) := by simp only [neg_mul, mul_neg, mul_assoc]
            rw [h2]; congr 1
            have h3 := congrArg (· * invB11 j11) (hj_conj (-x₂.out.2.1 ⟨0, 1⟩))
            rw [mul_assoc, mul_invB11 j11_ne_zero, mul_one] at h3
            exact h3.symm
          · intro h
            calc x₁.out.2.1 ⟨0, 1⟩ * (u₂ * j11) = (x₁.out.2.1 ⟨0, 1⟩ * u₂) * j11 := (mul_assoc _ _ _).symm
              _ = u₂ * (j11Conj (-x₂.out.2.1 ⟨0, 1⟩) * j11) := by rw [h, mul_assoc]
              _ = -(u₂ * j11) * x₂.out.2.1 ⟨0, 1⟩ := by rw [hj_conj]; simp only [mul_neg, neg_mul, mul_assoc]
        tauto
      have hC2 : clKAct11 hD_neg hD_fund C₂⁻¹ (⟦⟨x₁.out.1, x₁.out.2⟩⟧ : X11 D) = ⟦⟨x₂.out.1, φ₂W⟩⟧ := by
        have hmk : (⟦⟨x₂.out.1, φ₂W⟩⟧ : X11 D) = tau11 D (conjX11 D x₂) := by
          conv_rhs => rw [← Quotient.out_eq x₂]
          rfl
        rw [hmk, show (⟨x₁.out.1, x₁.out.2⟩ : Σ b, Emb11 D b) = x₁.out from rfl, Quotient.out_eq]
        change clKAct11 hD_neg hD_fund C₂⁻¹ (clKAct11 hD_neg hD_fund (g * A₀) (baseX11 hD_neg hD_fund hχ11)) =
          tau11 D (conjX11 D (clKAct11 hD_neg hD_fund (g * B₀) (baseX11 hD_neg hD_fund hχ11)))
        rw [← clKAct11_mul, conjX11_clKAct11, clKAct11_tau11, ← clKAct11_CW11, ← clKAct11_mul]
        congr 1
        have hg_inv : g⁻¹ = g := (eq_inv_of_mul_eq_one_right hg2).symm
        calc g * A₀ * C₂⁻¹ = (C₁ * C₂ * C_W)⁻¹ * C₁ * C_W * g * A₀ := by
              rw [mul_inv, mul_inv, mul_assoc (C₁⁻¹ * C₂⁻¹) C_W⁻¹ C₁, mul_comm C_W⁻¹ C₁,
                ← mul_assoc (C₁⁻¹ * C₂⁻¹) C₁, mul_comm C₁⁻¹ C₂⁻¹, mul_assoc C₂⁻¹ C₁⁻¹ C₁,
                inv_mul_cancel, mul_one, mul_assoc C₂⁻¹ C_W⁻¹ C_W, inv_mul_cancel, mul_one,
                mul_comm C₂⁻¹ g, mul_assoc g C₂⁻¹ A₀, mul_comm C₂⁻¹ A₀, mul_assoc]
          _ = (A₀ * A₀)⁻¹ * C₁ * C_W * g * A₀ := by rw [hA₀]
          _ = C_W * (g * B₀)⁻¹ := by
              rw [mul_inv, mul_inv, hg_inv]
              simp only [B₀, mul_inv, inv_inv]
              rw [mul_comm A₀⁻¹ C₁, mul_assoc A₀⁻¹ A₀⁻¹ C₁, mul_right_comm (A₀⁻¹ * (A₀⁻¹ * C₁)) C_W g,
                mul_right_comm _ C_W A₀, mul_right_comm _ g A₀, mul_assoc A₀⁻¹ (A₀⁻¹ * C₁) A₀,
                mul_comm (A₀⁻¹ * C₁) A₀, ← mul_assoc A₀⁻¹ A₀, inv_mul_cancel, one_mul,
                mul_comm (A₀⁻¹ * C₁) g, mul_assoc g, mul_comm (A₀⁻¹ * C₁) C_W,
                mul_left_comm g C_W, mul_comm A₀⁻¹ C₁]
      have hcard2 := card_intertwining_11_eq hD_neg hD_fund C₂⁻¹ hC2 hn₂_pos
      rw [inv_inv] at hcard2
      rw [hcard1, hset2, hcard2]; ring
    -- Define `All = Σ g : ↥G2, ↥(Uset g)`!
    let : ∀ g : ↥G2, Fintype ↥(Uset g.1) := fun g ↦ (hUset_fin g.1).fintype
    let All := Σ g : ↥G2, ↥(Uset g.1)
    set S_all := GrossGenus.primeDiscrsOf hD_fund
    set S_notT := S_all \ T
    -- Define `sig : All → (↥S_notT → Bool)`:
    let sig (a : All) (P : ↥S_notT) : Bool :=
      decide (∃ z ∈ bimod11 (e (a.1.1 * A₀)).1.out.1 (e (a.1.1 * B₀)).1.out.1,
        (e (a.1.1 * A₀)).1.out.2.1 ⟨0, 1⟩ * (a.2.1.1 + a.2.1.2 * j11) = P.1 • z)
    -- Show `a` glues globally (belongs to `GluingSet11`) iff `sig a = fun _ ↦ true`!
    have hglue_iff_sig : ∀ a : All,
        a.2.1 ∈ GluingSet11 (e (a.1.1 * A₀)).1.out.2 (e (a.1.1 * B₀)).1.out.2 n₁ n₂ ↔
          sig a = fun _ ↦ true := by
      intro ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩
      let φ₁ := (e (g * A₀)).1.out.2
      let φ₂ := (e (g * B₀)).1.out.2
      let i₁ := (e (g * A₀)).1.out.1
      let i₂ := (e (g * B₀)).1.out.1
      have hu₂j : u₂ * j11 ∈ bimod11 i₁ i₂ := bimod11_mul_O11 i₁ i₂ hu₂ (j11_mem_O11 i₂)
      have hδ₁_O11 : φ₁.1 ⟨0, 1⟩ ∈ O11 i₁ := by
        have h2ω : (2 : ℤ) • φ₁.1 (omegaD D) - (D : B11) = φ₁.1 ⟨0, 1⟩ := by
          have := congrArg φ₁.1 (two_smul_omegaD_sub_D (D := D))
          rw [map_sub, map_smul] at this
          have hD_map : φ₁.1 ((D : ℚ) : K) = (D : B11) := by
            change φ₁.1 (algebraMap ℚ K (D : ℚ)) = (D : B11); rw [AlgHom.commutes]; ext <;> simp
          rw [hD_map] at this; exact_mod_cast this
        rw [← h2ω]; exact (O11 i₁).sub_mem ((O11 i₁).zsmul_mem φ₁.2 2) (intCast_mem (O11 i₁) D)
      have hmem_prod : φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11) ∈ bimod11 i₁ i₂ :=
        O11_mul_bimod11 i₁ i₂ hδ₁_O11 ((bimod11 i₁ i₂).add_mem hu₁ hu₂j)
      have hD_iff : (∃ b ∈ bimod11 i₁ i₂, φ₁.1 ⟨0, 1⟩ * b = u₁ + u₂ * j11) ↔
          (∃ z ∈ bimod11 i₁ i₂, φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11) = D • z) := by
        have hD_ne : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_neg.ne
        constructor
        · rintro ⟨b, hb, hbeq⟩
          refine ⟨b, hb, ?_⟩
          rw [← hbeq, ← mul_assoc, phi_delta_sq φ₁.1]
          rw [← Int.cast_smul_eq_zsmul ℚ]; ext <;> simp
        · rintro ⟨z, hz, hzeq⟩
          refine ⟨z, hz, ?_⟩
          have h1 := congrArg (φ₁.1 ⟨0, 1⟩ * ·) hzeq
          rw [← mul_assoc, phi_delta_sq φ₁.1, Algebra.mul_smul_comm] at h1
          have h2 : ((D : ℚ) : B11) * (u₁ + u₂ * j11) = D • (u₁ + u₂ * j11) := by
            rw [← Int.cast_smul_eq_zsmul ℚ]; ext <;> simp <;> ring
          rw [h2] at h1
          have h3 := congrArg ((D : ℚ)⁻¹ • ·) h1
          rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul,
            inv_mul_cancel₀ hD_ne, one_smul, one_smul] at h3
          exact h3.symm
      rw [GluingSet11, Set.mem_ofPred_eq]
      have hiff_all : (u₁ ∈ bimod11 i₁ i₂ ∧ u₂ ∈ bimod11 i₁ i₂ ∧
            φ₁.1 ⟨0, 1⟩ * u₁ = u₁ * φ₂.1 ⟨0, 1⟩ ∧
            φ₁.1 ⟨0, 1⟩ * (u₂ * j11) = -(u₂ * j11) * φ₂.1 ⟨0, 1⟩ ∧
            nrd u₁ = nrdScale11 i₁ i₂ * (n₁ : ℚ) ∧
            nrd u₂ = nrdScale11 i₁ i₂ * (n₂ : ℚ) ∧
            ∃ b ∈ bimod11 i₁ i₂, φ₁.1 ⟨0, 1⟩ * b = u₁ + u₂ * j11) ↔
          ∀ P ∈ S_all, ∃ z ∈ bimod11 i₁ i₂, φ₁.1 ⟨0, 1⟩ * (u₁ + u₂ * j11) = P • z := by
        rw [hD_iff, bimod11_div_D_iff_forall_primeDiscr hD_fund hmem_prod]
        exact ⟨fun h ↦ h.2.2.2.2.2.2, fun h ↦ ⟨hu₁, hu₂, hc₁, hc₂, hn₁', hn₂', h⟩⟩
      rw [hiff_all]
      constructor
      · intro h; ext ⟨P, hP_sdiff⟩
        simp only [sig, decide_eq_true_eq]
        exact h P (Finset.mem_sdiff.mp hP_sdiff).1
      · intro h P hP
        by_cases hPT : P ∈ T
        · have hp_dvd : GrossTraceLocal.primeOfPrimeDiscr P ∣ n₁ := (Finset.mem_filter.mp hPT).2
          by_cases hp2 : GrossTraceLocal.primeOfPrimeDiscr P = 2
          · exact even_gluing_p_dvd_n1_11 hD_neg hD_fund hP hp2 hu₁ hu₂ hc₁ hc₂ hn₁' hn₂' hn₁_sum (hp2 ▸ hp_dvd)
          · -- Odd `P ∈ T`: `p ∣ n₁` AND `p ∣ n₂`!
            obtain ⟨hp_prime, _, _, hp_dvd_D, _, hp_ne11⟩ := primeDiscrsOf_props11 hD_neg hD_fund hχ11 hP
            have hp_dvd_n2 : GrossTraceLocal.primeOfPrimeDiscr P ∣ n₂ := by
              have h1 : GrossTraceLocal.primeOfPrimeDiscr P ∣ m * D.natAbs := dvd_mul_of_dvd_right hp_dvd_D m
              rw [← hn₁_sum] at h1
              have h2 : GrossTraceLocal.primeOfPrimeDiscr P ∣ 11 * n₂ := (Nat.dvd_add_right hp_dvd).mp h1
              exact (hp_prime.dvd_mul.mp h2).resolve_left (fun h11 ↦
                hp_ne11 (((Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp h11).resolve_left hp_prime.ne_one))
            obtain ⟨z₁, hz₁, heq₁⟩ := odd_gluing_p_dvd_n1_11 hD_neg hD_fund hP hp2 hu₁ hc₁ hn₁' hp_dvd
            -- For `u₂ * j11`: `φ₁ ⟨0, 1⟩ * (u₂ * j11) = -(u₂ * j11) * φ₂ ⟨0, 1⟩` = `(u₂ * j11) * (φ₂ ∘ conjK) ⟨0, 1⟩`!
            let φ₂c : Emb11 D i₂ := ⟨φ₂.1.comp (conjK D), by
              have hconj_ω : conjK D (omegaD D) = ((D : ℚ) : K) - omegaD D := by
                change (⟨(D : ℚ) / 2, -(1 / 2)⟩ : K) = ⟨(D : ℚ), 0⟩ - ⟨(D : ℚ) / 2, 1 / 2⟩
                apply QuadraticAlgebra.ext <;> simp; ring
              change φ₂.1 (conjK D (omegaD D)) ∈ O11 i₂
              rw [hconj_ω, map_sub]
              have hD_map : φ₂.1 ((D : ℚ) : K) = (D : B11) := by
                change φ₂.1 (algebraMap ℚ K (D : ℚ)) = (D : B11); rw [AlgHom.commutes]; ext <;> simp
              rw [hD_map]; exact (O11 i₂).sub_mem (intCast_mem (O11 i₂) D) φ₂.2⟩
            have hc₂' : φ₁.1 ⟨0, 1⟩ * (u₂ * j11) = (u₂ * j11) * φ₂c.1 ⟨0, 1⟩ := by
              have hneg : φ₂c.1 ⟨0, 1⟩ = -φ₂.1 ⟨0, 1⟩ := by
                change φ₂.1 ⟨0, -1⟩ = -φ₂.1 ⟨0, 1⟩
                rw [show (⟨0, -1⟩ : K) = -⟨0, 1⟩ by ext <;> simp, map_neg]
              rw [hneg, mul_neg, ← neg_mul]; exact hc₂
            have hn₂j : nrd (u₂ * j11) = nrdScale11 i₁ i₂ * ((11 * n₂ : ℕ) : ℚ) := by
              rw [nrd_mul_B11, hn₂', nrd_j11]; push_cast; ring
            obtain ⟨z₂, hz₂, heq₂⟩ := odd_gluing_p_dvd_n1_11 hD_neg hD_fund hP hp2 hu₂j hc₂' hn₂j
              (dvd_mul_of_dvd_right hp_dvd_n2 11)
            refine ⟨z₁ + z₂, (bimod11 i₁ i₂).add_mem hz₁ hz₂, ?_⟩
            rw [mul_add, heq₁, heq₂, smul_add]
        · have hP_sdiff : P ∈ S_notT := Finset.mem_sdiff.mpr ⟨hP, hPT⟩
          have h1 := congrFun h ⟨P, hP_sdiff⟩
          simpa only [sig, decide_eq_true_eq] using h1
    -- Relate `∑ g ∈ G2, (GluingSet11 ...).ncard` to `(Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card`!
    have hsum_eq_filter :
        ∑ g ∈ G2, (GluingSet11 (e (g * A₀)).1.out.2 (e (g * B₀)).1.out.2 n₁ n₂).ncard =
          (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card := by
      have h1 : ∀ g : ↥G2,
          (GluingSet11 (e (g.1 * A₀)).1.out.2 (e (g.1 * B₀)).1.out.2 n₁ n₂).ncard =
            (Finset.univ.filter (fun u : ↥(Uset g.1) ↦ sig ⟨g, u⟩ = fun _ ↦ true)).card := by
        intro g
        have hsub : GluingSet11 (e (g.1 * A₀)).1.out.2 (e (g.1 * B₀)).1.out.2 n₁ n₂ ⊆ Uset g.1 :=
          fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩
        have hfin : (GluingSet11 (e (g.1 * A₀)).1.out.2 (e (g.1 * B₀)).1.out.2 n₁ n₂).Finite :=
          (hUset_fin g.1).subset hsub
        rw [Set.ncard_eq_toFinset_card _ hfin]
        refine Finset.card_bij (fun p hp ↦ ⟨p, hsub (hfin.mem_toFinset.mp hp)⟩) ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (hglue_iff_sig ⟨g, ⟨p, hsub (hfin.mem_toFinset.mp hp)⟩⟩).mp
            (hfin.mem_toFinset.mp hp)⟩
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro u hu
          have hmem := (hglue_iff_sig ⟨g, u⟩).mpr (Finset.mem_filter.mp hu).2
          exact ⟨u.1, hfin.mem_toFinset.mpr hmem, Subtype.ext rfl⟩
      rw [← Finset.sum_coe_sort G2]
      simp_rw [h1]
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun a _ ↦ a) ?_ ?_ ?_
      · intro a ha
        rw [Finset.mem_sigma] at ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha.2).2⟩
      · intro _ _ _ _ h; exact h
      · intro a ha
        exact ⟨a, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩⟩, rfl⟩
    -- Sign-flip bijection `T_{P₀}` for every `P₀ ∈ S_notT`!
    have hflip_le : ∀ (P₀ : ↥S_notT) (σ : ↥S_notT → Bool),
        (Finset.univ.filter (fun a : All ↦ sig a = σ)).card ≤
          (Finset.univ.filter (fun a : All ↦ sig a = Function.update σ P₀ !(σ P₀))).card := by
      intro ⟨P₀, hP₀_sdiff⟩ σ
      have hP₀ : P₀ ∈ S_all := (Finset.mem_sdiff.mp hP₀_sdiff).1
      have hP₀_notT : P₀ ∉ T := (Finset.mem_sdiff.mp hP₀_sdiff).2
      set p₀ := GrossTraceLocal.primeOfPrimeDiscr P₀
      obtain ⟨hp₀_prime, _, hP₀_dvd_D, hp₀_dvd_D, _, hp₀_ne11⟩ := primeDiscrsOf_props11 hD_neg hD_fund hχ11 hP₀
      have hp₀_ndvd : ¬ p₀ ∣ n₁ := fun h ↦ hP₀_notT (Finset.mem_filter.mpr ⟨hP₀, h⟩)
      obtain ⟨𝔭₀, _, h𝔭₀_prime, h𝔭₀_norm, h𝔭₀_sq, h𝔭₀_conj, _, _⟩ := ramifiedPrimeOfDvd11 hD_neg hD_fund hP₀
      let g₀ : ClassGroup (𝓞 K) := ClassGroup.mk0 𝔭₀
      have hg₀_sq : g₀ * g₀ = 1 := by
        rw [← map_mul, ClassGroup.mk0_eq_one_iff]; exact ⟨(p₀ : 𝓞 K), h𝔭₀_sq⟩
      -- Choose `h_of x` representing `𝔭₀` at every `x : X11 D`!
      have hh_ex : ∀ x : X11 D,
          let x' := clKAct11 hD_neg hD_fund g₀ x
          ∃ (h : B11), h ≠ 0 ∧
            idealProd11 x.out.2.1 (R11 x.out.1) 𝔭₀.1 = (R11 x'.out.1).map (AddMonoidHom.mulRight h) ∧
            (∀ z, x'.out.2.1 z = h * x.out.2.1 z * invB11 h) ∧
            nrd h * (if x'.out.1 then (2 : ℚ) else 1) = (p₀ : ℚ) * (if x.out.1 then (2 : ℚ) else 1) :=
        fun x ↦ by
          obtain ⟨h, hh, hL, hconj, hnrd⟩ := idealAct_rep_of_X11 hD_neg hD_fund 𝔭₀ x
          exact ⟨h, hh, hL, hconj, by rwa [h𝔭₀_norm] at hnrd⟩
      choose h_of hh_ne hh_L hh_conj hh_nrd using hh_ex
      -- `T_map : All → All` sends `(g, (u₁, u₂))` to `(g₀ * g, (u₁', u₂'))`:
      have hT_mem : ∀ a : All,
          let g' : ↥G2 := ⟨g₀ * a.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hg2 : a.1.1 * a.1.1 = 1 := (Finset.mem_filter.mp a.1.2).2
            calc (g₀ * a.1.1) * (g₀ * a.1.1) = (g₀ * g₀) * (a.1.1 * a.1.1) := mul_mul_mul_comm _ _ _ _
              _ = 1 := by rw [hg₀_sq, hg2, mul_one]⟩⟩
          let x₁ := (e (a.1.1 * A₀)).1
          let x₂ := (e (a.1.1 * B₀)).1
          let x₁' := (e (g'.1 * A₀)).1
          let x₂' := (e (g'.1 * B₀)).1
          let h₁ := h_of x₁
          let h₂ := h_of x₂
          let u₁' := sBimod11 x₁'.out.1 x₂'.out.1 • (h₁ * ((sBimod11 x₁.out.1 x₂.out.1)⁻¹ • a.2.1.1) * invB11 h₂)
          let u₂' := sBimod11 x₁'.out.1 x₂'.out.1 • (h₁ * ((sBimod11 x₁.out.1 x₂.out.1)⁻¹ • a.2.1.2) * invB11 (j11Conj h₂))
          (u₁', u₂') ∈ Uset g'.1 := by
        intro ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩
        dsimp only
        set x₁ := (e (g * A₀)).1; set x₂ := (e (g * B₀)).1
        set x₁' := (e (g₀ * g * A₀)).1; set x₂' := (e (g₀ * g * B₀)).1
        have hx₁' : clKAct11 hD_neg hD_fund g₀ x₁ = x₁' := by
          change clKAct11 hD_neg hD_fund g₀ (clKAct11 hD_neg hD_fund (g * A₀) (baseX11 hD_neg hD_fund hχ11)) =
            clKAct11 hD_neg hD_fund (g₀ * g * A₀) (baseX11 hD_neg hD_fund hχ11)
          rw [← clKAct11_mul]; congr 1; rw [mul_comm (g * A₀) g₀, mul_assoc]
        have hx₂' : clKAct11 hD_neg hD_fund g₀ x₂ = x₂' := by
          change clKAct11 hD_neg hD_fund g₀ (clKAct11 hD_neg hD_fund (g * B₀) (baseX11 hD_neg hD_fund hχ11)) =
            clKAct11 hD_neg hD_fund (g₀ * g * B₀) (baseX11 hD_neg hD_fund hχ11)
          rw [← clKAct11_mul]; congr 1; rw [mul_comm (g * B₀) g₀, mul_assoc]
        set h₁ := h_of x₁; set h₂ := h_of x₂
        have hh₁_ne : h₁ ≠ 0 := hh_ne x₁; have hh₂_ne : h₂ ≠ 0 := hh_ne x₂
        have hh₁_L : idealProd11 x₁.out.2.1 (R11 x₁.out.1) 𝔭₀.1 = (R11 x₁'.out.1).map (AddMonoidHom.mulRight h₁) :=
          hx₁' ▸ hh_L x₁
        have hh₂_L : idealProd11 x₂.out.2.1 (R11 x₂.out.1) 𝔭₀.1 = (R11 x₂'.out.1).map (AddMonoidHom.mulRight h₂) :=
          hx₂' ▸ hh_L x₂
        have hh₁_c : ∀ z, x₁'.out.2.1 z = h₁ * x₁.out.2.1 z * invB11 h₁ := hx₁' ▸ hh_conj x₁
        have hh₂_c : ∀ z, x₂'.out.2.1 z = h₂ * x₂.out.2.1 z * invB11 h₂ := hx₂' ▸ hh_conj x₂
        have hh₁_n : nrd h₁ * (if x₁'.out.1 then (2 : ℚ) else 1) = (p₀ : ℚ) * (if x₁.out.1 then (2 : ℚ) else 1) :=
          hx₁' ▸ hh_nrd x₁
        have hh₂_n : nrd h₂ * (if x₂'.out.1 then (2 : ℚ) else 1) = (p₀ : ℚ) * (if x₂.out.1 then (2 : ℚ) else 1) :=
          hx₂' ▸ hh_nrd x₂
        set v₁ := (sBimod11 x₁.out.1 x₂.out.1)⁻¹ • u₁
        set v₂ := (sBimod11 x₁.out.1 x₂.out.1)⁻¹ • u₂
        have hv₁_R : ∀ r ∈ R11 x₁.out.1, r * v₁ ∈ R11 x₂.out.1 :=
          (mem_bimod11_iff_R11_mul _ _ v₁).mp (by rwa [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero _ _), one_smul])
        have hv₂_R : ∀ r ∈ R11 x₁.out.1, r * v₂ ∈ R11 x₂.out.1 :=
          (mem_bimod11_iff_R11_mul _ _ v₂).mp (by rwa [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero _ _), one_smul])
        -- `v₁` intertwines `x₁` and `x₂` on all of `K`:
        have hv₁_comm : ∀ z : K, x₁.out.2.1 z * v₁ = v₁ * x₂.out.2.1 z := fun z ↦ by
          have hδ : x₁.out.2.1 ⟨0, 1⟩ * v₁ = v₁ * x₂.out.2.1 ⟨0, 1⟩ := by
            simp only [v₁, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hc₁]
          have hz : z = (⟨z.re, 0⟩ : K) + z.im • (⟨0, 1⟩ : K) := by ext <;> simp
          have hre₁ : x₁.out.2.1 ⟨z.re, 0⟩ = algebraMap ℚ B11 z.re := by
            change x₁.out.2.1 (algebraMap ℚ K z.re) = _; exact AlgHom.commutes _ z.re
          have hre₂ : x₂.out.2.1 ⟨z.re, 0⟩ = algebraMap ℚ B11 z.re := by
            change x₂.out.2.1 (algebraMap ℚ K z.re) = _; exact AlgHom.commutes _ z.re
          have hre_comm : algebraMap ℚ B11 z.re * v₁ = v₁ * algebraMap ℚ B11 z.re := Algebra.commutes z.re v₁
          rw [hz, map_add, map_smul, map_add, map_smul, hre₁, hre₂,
            add_mul, mul_add, hre_comm, Algebra.smul_mul_assoc z.im, hδ, Algebra.mul_smul_comm z.im]
        -- `u₁' ∈ bimod11 x₁'.out.1 x₂'.out.1`:
        have hu₁'_bi : sBimod11 x₁'.out.1 x₂'.out.1 • (h₁ * v₁ * invB11 h₂) ∈ bimod11 x₁'.out.1 x₂'.out.1 := by
          rw [mem_bimod11_iff_R11_mul]
          intro r hr
          have hrh₁ : r * h₁ ∈ idealProd11 x₁.out.2.1 (R11 x₁.out.1) 𝔭₀.1 := hh₁_L ▸ ⟨r, hr, rfl⟩
          have hrh₁v : (r * h₁) * v₁ ∈ idealProd11 x₂.out.2.1 (R11 x₂.out.1) 𝔭₀.1 := by
            have hind : ∀ y ∈ idealProd11 x₁.out.2.1 (R11 x₁.out.1) 𝔭₀.1,
                y * v₁ ∈ idealProd11 x₂.out.2.1 (R11 x₂.out.1) 𝔭₀.1 := by
              intro y hy
              induction hy using AddSubgroup.closure_induction with
              | mem _ hx =>
                obtain ⟨a, ha, α, hα, rfl⟩ := hx
                rw [mul_assoc, hv₁_comm (α : K), ← mul_assoc]
                exact AddSubgroup.subset_closure ⟨a * v₁, hv₁_R a ha, α, hα, rfl⟩
              | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
              | add x y _ _ ihx ihy => rw [add_mul]; exact AddSubgroup.add_mem _ ihx ihy
              | neg x _ ihx => rw [neg_mul]; exact AddSubgroup.neg_mem _ ihx
            exact hind (r * h₁) hrh₁
          rw [hh₂_L] at hrh₁v
          obtain ⟨s, hs, hsh₂⟩ := hrh₁v
          have heq : r * (h₁ * v₁ * invB11 h₂) = s := by
            have : (r * h₁) * v₁ = s * h₂ := hsh₂.symm
            calc r * (h₁ * v₁ * invB11 h₂) = ((r * h₁) * v₁) * invB11 h₂ := by simp only [mul_assoc]
              _ = (s * h₂) * invB11 h₂ := by rw [this]
              _ = s := by rw [mul_assoc, mul_invB11 hh₂_ne, mul_one]
          rwa [heq]
        -- Helper: `j11Conj h₂ * j11 = j11 * h₂` and `invB11 (j11Conj h₂) * j11 = j11 * invB11 h₂`!
        have hj_h₂ : j11Conj h₂ * j11 = j11 * h₂ := by
          change ((-1 / 11 : ℚ) • (j11 * h₂ * j11)) * j11 = j11 * h₂
          rw [Algebra.smul_mul_assoc, mul_assoc (j11 * h₂), j11_sq]
          have h1 : (j11 * h₂) * (⟨-11, 0, 0, 0⟩ : B11) = (-11 : ℚ) • (j11 * h₂) := by ext <;> simp <;> ring
          rw [h1, smul_smul]; norm_num
        have hch₂_ne : j11Conj h₂ ≠ 0 := fun h0 ↦ hh₂_ne (by
          have := congrArg j11Conj h0; rwa [j11Conj_invol, map_zero] at this)
        have hinv_ch₂ : invB11 (j11Conj h₂) = j11Conj (invB11 h₂) := by
          have hmul : j11Conj h₂ * j11Conj (invB11 h₂) = 1 := by
            rw [← map_mul, mul_invB11 hh₂_ne, map_one]
          have := congrArg (invB11 (j11Conj h₂) * ·) hmul
          rw [← mul_assoc, invB11_mul hch₂_ne, one_mul, mul_one] at this
          exact this.symm
        have hinv_ch₂_j : invB11 (j11Conj h₂) * j11 = j11 * invB11 h₂ := by
          rw [hinv_ch₂]
          change ((-1 / 11 : ℚ) • (j11 * invB11 h₂ * j11)) * j11 = j11 * invB11 h₂
          rw [Algebra.smul_mul_assoc, mul_assoc (j11 * invB11 h₂), j11_sq]
          have h1 : (j11 * invB11 h₂) * (⟨-11, 0, 0, 0⟩ : B11) = (-11 : ℚ) • (j11 * invB11 h₂) := by ext <;> simp <;> ring
          rw [h1, smul_smul]; norm_num
        -- `v₂ * j11` anti-intertwines `x₁` and `x₂`, i.e., `x₁ z * (v₂ * j11) = (v₂ * j11) * x₂ (conjK z)`!
        have hv₂j_comm : ∀ z : K, x₁.out.2.1 z * (v₂ * j11) = (v₂ * j11) * x₂.out.2.1 (conjK D z) := fun z ↦ by
          have hδ : x₁.out.2.1 ⟨0, 1⟩ * (v₂ * j11) = -(v₂ * j11) * x₂.out.2.1 ⟨0, 1⟩ := by
            simp only [v₂, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_mul, smul_neg, hc₂]
          have hz : z = (⟨z.re, 0⟩ : K) + z.im • (⟨0, 1⟩ : K) := by ext <;> simp
          have hzc : conjK D z = (⟨z.re, 0⟩ : K) - z.im • (⟨0, 1⟩ : K) := by ext <;> simp [conjK]
          have hre₁ : x₁.out.2.1 ⟨z.re, 0⟩ = algebraMap ℚ B11 z.re := by
            change x₁.out.2.1 (algebraMap ℚ K z.re) = _; exact AlgHom.commutes _ z.re
          have hre₂ : x₂.out.2.1 ⟨z.re, 0⟩ = algebraMap ℚ B11 z.re := by
            change x₂.out.2.1 (algebraMap ℚ K z.re) = _; exact AlgHom.commutes _ z.re
          have hre_comm : algebraMap ℚ B11 z.re * (v₂ * j11) = (v₂ * j11) * algebraMap ℚ B11 z.re :=
            Algebra.commutes z.re (v₂ * j11)
          conv_lhs => rw [hz]
          conv_rhs => rw [hzc]
          rw [map_add, map_sub, map_smul, map_smul, hre₁, hre₂,
            add_mul, mul_sub, hre_comm, Algebra.smul_mul_assoc z.im, hδ, Algebra.mul_smul_comm z.im]
          simp only [neg_mul, sub_eq_add_neg, smul_neg]
        -- `u₂' ∈ bimod11 x₁'.out.1 x₂'.out.1`:
        have hu₂'_bi : sBimod11 x₁'.out.1 x₂'.out.1 • (h₁ * v₂ * invB11 (j11Conj h₂)) ∈ bimod11 x₁'.out.1 x₂'.out.1 := by
          rw [mem_bimod11_iff_R11_mul]
          intro r hr
          have hrh₁ : r * h₁ ∈ idealProd11 x₁.out.2.1 (R11 x₁.out.1) 𝔭₀.1 := hh₁_L ▸ ⟨r, hr, rfl⟩
          -- `j11Conj (R11 i) = R11 i` and `conjIdeal 𝔭₀ = 𝔭₀`!
          have hrh₁v : (r * h₁) * v₂ ∈ (R11 x₂'.out.1).map (AddMonoidHom.mulRight (j11Conj h₂)) := by
            -- Apply `j11Conj` to `hh₂_L`: `((r * h₁) * v₂) * j11 = (r * h₁) * (v₂ * j11) ∈ idealProd11 x₂ (R11 x₂) 𝔭₀ = (R11 x₂') * h₂`!
            -- Wait: `r * h₁ * v₂ * j11 ∈ (R11 x₂') * h₂` ⇒ `r * h₁ * v₂ ∈ (R11 x₂') * (h₂ * invB11 j11)`?
            -- NO! `j11` is on the RIGHT, not conjugated!
            -- Instead: `x₁ z * v₂ = v₂ * j11Conj (x₂ (conjK z))`!
            -- Apply `j11Conj` to `hh₂_L`:
            have hL_conj : idealProd11 (j11Conj.toAlgHom.comp (x₂.out.2.1.comp (conjK D))) (R11 x₂.out.1) 𝔭₀.1 =
                (R11 x₂'.out.1).map (AddMonoidHom.mulRight (j11Conj h₂)) := by
              ext w
              have h1 : w ∈ (R11 x₂'.out.1).map (AddMonoidHom.mulRight (j11Conj h₂)) ↔
                  j11Conj w ∈ (R11 x₂'.out.1).map (AddMonoidHom.mulRight h₂) := by
                constructor
                · rintro ⟨a, ha, rfl⟩
                  exact ⟨j11Conj a, j11Conj_R11 x₂'.out.1 ha, by change j11Conj a * h₂ = j11Conj (a * j11Conj h₂); rw [map_mul, j11Conj_invol]⟩
                · rintro ⟨a, ha, hw⟩
                  change a * h₂ = j11Conj w at hw
                  exact ⟨j11Conj a, j11Conj_R11 x₂'.out.1 ha, by
                    change j11Conj a * j11Conj h₂ = w; rw [← map_mul, hw, j11Conj_invol]⟩
              rw [h1, ← hh₂_L]
              clear h1
              constructor
              · intro hw
                induction hw using AddSubgroup.closure_induction with
                | mem _ hx =>
                  obtain ⟨a, ha, α, hα, rfl⟩ := hx
                  rw [map_mul]
                  have hα' : conjOK α ∈ 𝔭₀.1 := by rw [← h𝔭₀_conj, mem_conjIdeal_iff, conjOK_invol]; exact hα
                  have heq : j11Conj (j11Conj (x₂.out.2.1 (conjK D (α : K)))) = x₂.out.2.1 ((conjOK α : 𝓞 K) : K) := by
                    rw [j11Conj_invol]; rfl
                  exact AddSubgroup.subset_closure ⟨j11Conj a, j11Conj_R11 x₂.out.1 ha, conjOK α, hα', heq.symm ▸ rfl⟩
                | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
                | add x y _ _ ihx ihy => rw [map_add]; exact AddSubgroup.add_mem _ ihx ihy
                | neg x _ ihx => rw [map_neg]; exact AddSubgroup.neg_mem _ ihx
              · intro hw
                have hind : ∀ y ∈ idealProd11 x₂.out.2.1 (R11 x₂.out.1) 𝔭₀.1,
                    j11Conj y ∈ idealProd11 (j11Conj.toAlgHom.comp (x₂.out.2.1.comp (conjK D))) (R11 x₂.out.1) 𝔭₀.1 := by
                  intro y hy
                  induction hy using AddSubgroup.closure_induction with
                  | mem _ hx =>
                    obtain ⟨a, ha, α, hα, rfl⟩ := hx
                    rw [map_mul]
                    have hα' : conjOK α ∈ 𝔭₀.1 := by rw [← h𝔭₀_conj, mem_conjIdeal_iff, conjOK_invol]; exact hα
                    have heq : j11Conj (x₂.out.2.1 (α : K)) = j11Conj (x₂.out.2.1 (conjK D ((conjOK α : 𝓞 K) : K))) := by
                      congr 2; change (α : K) = conjK D (conjK D (α : K)); ext <;> simp [conjK]
                    exact AddSubgroup.subset_closure ⟨j11Conj a, j11Conj_R11 x₂.out.1 ha, conjOK α, hα', heq.symm ▸ rfl⟩
                  | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
                  | add x y _ _ ihx ihy => rw [map_add]; exact AddSubgroup.add_mem _ ihx ihy
                  | neg x _ ihx => rw [map_neg]; exact AddSubgroup.neg_mem _ ihx
                have h2 := hind (j11Conj w) hw
                rwa [j11Conj_invol] at h2
            rw [← hL_conj]
            have hv₂_c : ∀ z : K, x₁.out.2.1 z * v₂ = v₂ * j11Conj (x₂.out.2.1 (conjK D z)) := fun z ↦ by
              have h1 := congrArg (· * invB11 j11) (hv₂j_comm z)
              rw [← mul_assoc (x₁.out.2.1 z), mul_assoc (x₁.out.2.1 z * v₂), mul_invB11 j11_ne_zero, mul_one] at h1
              rw [h1, mul_assoc v₂, mul_assoc v₂]; congr 1
              have hj_y : j11Conj (x₂.out.2.1 (conjK D z)) * j11 = j11 * x₂.out.2.1 (conjK D z) := by
                change ((-1 / 11 : ℚ) • (j11 * x₂.out.2.1 (conjK D z) * j11)) * j11 = _
                rw [Algebra.smul_mul_assoc, mul_assoc (j11 * _), j11_sq]
                have h2 : (j11 * x₂.out.2.1 (conjK D z)) * (⟨-11, 0, 0, 0⟩ : B11) = (-11 : ℚ) • (j11 * x₂.out.2.1 (conjK D z)) := by
                  ext <;> simp <;> ring
                rw [h2, smul_smul]; norm_num
              have h3 := congrArg (· * invB11 j11) hj_y
              rw [mul_assoc, mul_invB11 j11_ne_zero, mul_one] at h3
              exact h3.symm
            have hind2 : ∀ y ∈ idealProd11 x₁.out.2.1 (R11 x₁.out.1) 𝔭₀.1,
                y * v₂ ∈ idealProd11 (j11Conj.toAlgHom.comp (x₂.out.2.1.comp (conjK D))) (R11 x₂.out.1) 𝔭₀.1 := by
              intro y hy
              induction hy using AddSubgroup.closure_induction with
              | mem _ hx =>
                obtain ⟨a, ha, α, hα, rfl⟩ := hx
                rw [mul_assoc, hv₂_c (α : K), ← mul_assoc]
                exact AddSubgroup.subset_closure ⟨a * v₂, hv₂_R a ha, α, hα, rfl⟩
              | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
              | add x y _ _ ihx ihy => rw [add_mul]; exact AddSubgroup.add_mem _ ihx ihy
              | neg x _ ihx => rw [neg_mul]; exact AddSubgroup.neg_mem _ ihx
            exact hind2 (r * h₁) hrh₁
          obtain ⟨s, hs, hsh₂⟩ := hrh₁v
          have heq : r * (h₁ * v₂ * invB11 (j11Conj h₂)) = s := by
            have : (r * h₁) * v₂ = s * j11Conj h₂ := hsh₂.symm
            calc r * (h₁ * v₂ * invB11 (j11Conj h₂)) = ((r * h₁) * v₂) * invB11 (j11Conj h₂) := by simp only [mul_assoc]
              _ = (s * j11Conj h₂) * invB11 (j11Conj h₂) := by rw [this]
              _ = s := by rw [mul_assoc, mul_invB11 hch₂_ne, mul_one]
          rwa [heq]
        -- Norms of `u₁'` and `u₂'`:
        have hn_inv : ∀ y : B11, y ≠ 0 → nrd (invB11 y) = (nrd y)⁻¹ := fun y hy ↦ by
          have h1 := congrArg nrd (mul_invB11 hy)
          rw [nrd_mul_B11, show nrd (1 : B11) = 1 by simp [nrd]] at h1
          exact eq_inv_of_mul_eq_one_right h1
        have hn_jconj : nrd (j11Conj h₂) = nrd h₂ := by
          have h1 := congrArg nrd hj_h₂
          rw [nrd_mul_B11, nrd_mul_B11, nrd_j11] at h1; linarith
        have hsc_ratio : ∀ (a b a' b' : Bool),
            (sBimod11 a' b') ^ 2 * ((sBimod11 a b)⁻¹ ^ 2 * nrdScale11 a b) *
              ((if a then (2 : ℚ) else 1) / (if a' then (2 : ℚ) else 1)) /
              ((if b then (2 : ℚ) else 1) / (if b' then (2 : ℚ) else 1)) = nrdScale11 a' b' := by
          intro a b a' b'; cases a <;> cases b <;> cases a' <;> cases b' <;>
            simp [sBimod11, nrdScale11] <;> norm_num
        have hn_smul : ∀ (c : ℚ) (y : B11), nrd (c • y) = c ^ 2 * nrd y := fun c y ↦ by simp [nrd]; ring
        have hp₀_ne : (p₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp₀_prime.ne_zero
        have hh₁_n' : nrd h₁ = (p₀ : ℚ) * ((if x₁.out.1 then (2 : ℚ) else 1) / (if x₁'.out.1 then (2 : ℚ) else 1)) := by
          have hne : (if x₁'.out.1 then (2 : ℚ) else 1) ≠ 0 := by cases x₁'.out.1 <;> norm_num
          field_simp [hne]; linarith
        have hh₂_n' : nrd h₂ = (p₀ : ℚ) * ((if x₂.out.1 then (2 : ℚ) else 1) / (if x₂'.out.1 then (2 : ℚ) else 1)) := by
          have hne : (if x₂'.out.1 then (2 : ℚ) else 1) ≠ 0 := by cases x₂'.out.1 <;> norm_num
          field_simp [hne]; linarith
        refine ⟨hu₁'_bi, hu₂'_bi, ?_, ?_, ?_, ?_⟩
        · rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; congr 1
          rw [hh₁_c ⟨0, 1⟩, hh₂_c ⟨0, 1⟩]
          have h1 : x₁.out.2.1 ⟨0, 1⟩ * v₁ = v₁ * x₂.out.2.1 ⟨0, 1⟩ := hv₁_comm ⟨0, 1⟩
          calc (h₁ * x₁.out.2.1 ⟨0, 1⟩ * invB11 h₁) * (h₁ * v₁ * invB11 h₂)
              = h₁ * (x₁.out.2.1 ⟨0, 1⟩ * (invB11 h₁ * h₁) * v₁) * invB11 h₂ := by simp only [mul_assoc]
            _ = h₁ * (v₁ * x₂.out.2.1 ⟨0, 1⟩) * invB11 h₂ := by rw [invB11_mul hh₁_ne, mul_one, h1]
            _ = (h₁ * v₁ * invB11 h₂) * (h₂ * x₂.out.2.1 ⟨0, 1⟩ * invB11 h₂) := by
                simp only [mul_assoc]; rw [← mul_assoc (invB11 h₂) h₂, invB11_mul hh₂_ne, one_mul]
        · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_mul, Algebra.smul_mul_assoc, ← smul_neg]
          congr 1; rw [← neg_mul]
          rw [mul_assoc (h₁ * v₂), hinv_ch₂_j, hh₁_c ⟨0, 1⟩, hh₂_c ⟨0, 1⟩]
          have h1 : x₁.out.2.1 ⟨0, 1⟩ * (v₂ * j11) = -(v₂ * j11) * x₂.out.2.1 ⟨0, 1⟩ := by
            simp only [v₂, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_mul, smul_neg, hc₂]
          calc (h₁ * x₁.out.2.1 ⟨0, 1⟩ * invB11 h₁) * (h₁ * v₂ * (j11 * invB11 h₂))
              = h₁ * (x₁.out.2.1 ⟨0, 1⟩ * (invB11 h₁ * h₁) * (v₂ * j11)) * invB11 h₂ := by simp only [mul_assoc]
            _ = h₁ * (-(v₂ * j11) * x₂.out.2.1 ⟨0, 1⟩) * invB11 h₂ := by rw [invB11_mul hh₁_ne, mul_one, h1]
            _ = -(h₁ * v₂ * (j11 * invB11 h₂)) * (h₂ * x₂.out.2.1 ⟨0, 1⟩ * invB11 h₂) := by
                simp only [neg_mul, mul_neg, mul_assoc]
                rw [← mul_assoc (invB11 h₂) h₂, invB11_mul hh₂_ne, one_mul]
        · rw [hn_smul, nrd_mul_B11, nrd_mul_B11, hn_inv h₂ hh₂_ne, hn_smul, hn₁', hh₁_n', hh₂_n']
          cases x₁.out.1 <;> cases x₂.out.1 <;> cases x₁'.out.1 <;> cases x₂'.out.1 <;>
            simp [sBimod11, nrdScale11] <;> field_simp [hp₀_ne]
        · rw [hn_smul, nrd_mul_B11, nrd_mul_B11, hn_inv _ hch₂_ne, hn_jconj, hn_smul, hn₂', hh₁_n', hh₂_n']
          cases x₁.out.1 <;> cases x₂.out.1 <;> cases x₁'.out.1 <;> cases x₂'.out.1 <;>
            simp [sBimod11, nrdScale11] <;> field_simp [hp₀_ne]
      let T_map (a : All) : All :=
        ⟨⟨g₀ * a.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hg2 : a.1.1 * a.1.1 = 1 := (Finset.mem_filter.mp a.1.2).2
            calc (g₀ * a.1.1) * (g₀ * a.1.1) = (g₀ * g₀) * (a.1.1 * a.1.1) := mul_mul_mul_comm _ _ _ _
              _ = 1 := by rw [hg₀_sq, hg2, mul_one]⟩⟩,
         ⟨(sBimod11 (e (g₀ * a.1.1 * A₀)).1.out.1 (e (g₀ * a.1.1 * B₀)).1.out.1 •
             (h_of (e (a.1.1 * A₀)).1 * ((sBimod11 (e (a.1.1 * A₀)).1.out.1 (e (a.1.1 * B₀)).1.out.1)⁻¹ • a.2.1.1) *
               invB11 (h_of (e (a.1.1 * B₀)).1)),
           sBimod11 (e (g₀ * a.1.1 * A₀)).1.out.1 (e (g₀ * a.1.1 * B₀)).1.out.1 •
             (h_of (e (a.1.1 * A₀)).1 * ((sBimod11 (e (a.1.1 * A₀)).1.out.1 (e (a.1.1 * B₀)).1.out.1)⁻¹ • a.2.1.2) *
               invB11 (j11Conj (h_of (e (a.1.1 * B₀)).1)))),
          hT_mem a⟩⟩
      -- `T_map` is injective!
      have hT_inj : Function.Injective T_map := by
        intro ⟨⟨g₁, hg₁⟩, ⟨⟨u₁, u₂⟩, hu⟩⟩ ⟨⟨g₂, hg₂⟩, ⟨⟨v₁, v₂⟩, hv⟩⟩ heq
        have hg_eq : g₁ = g₂ := mul_left_cancel (congrArg (fun a : All ↦ a.1.1) heq)
        subst hg_eq
        have hp_eq := congrArg (fun a : All ↦ a.2.1) heq
        have h1_eq := congrArg Prod.fst hp_eq
        have h2_eq := congrArg Prod.snd hp_eq
        dsimp only [T_map] at h1_eq h2_eq
        have hsmul_inj : ∀ {c : ℚ}, c ≠ 0 → ∀ {x y : B11}, c • x = c • y → x = y := fun {c} hc {x y} h ↦ by
          have := congrArg (c⁻¹ • ·) h; rwa [smul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, one_smul] at this
        have hmul_inj : ∀ {x y : B11}, x ≠ 0 → y ≠ 0 → ∀ {a b : B11}, x * a * y = x * b * y → a = b :=
          fun {x y} hx hy {a b} h ↦ by
            have h1 := congrArg (fun w ↦ invB11 x * w * invB11 y) h
            simp only [mul_assoc, mul_invB11 hy] at h1
            rw [mul_one, mul_one] at h1
            rwa [← mul_assoc (invB11 x), ← mul_assoc (invB11 x), invB11_mul hx, one_mul, one_mul] at h1
        have hch₂_ne : j11Conj (h_of (e (g₁ * B₀)).1) ≠ 0 := fun h0 ↦ hh_ne (e (g₁ * B₀)).1 (by
          have := congrArg j11Conj h0; rwa [j11Conj_invol, map_zero] at this)
        have hinv2_ne : invB11 (h_of (e (g₁ * B₀)).1) ≠ 0 := fun h0 ↦ one_ne_zero (by
          have := congrArg (h_of (e (g₁ * B₀)).1 * ·) h0
          rw [mul_invB11 (hh_ne (e (g₁ * B₀)).1), mul_zero] at this; exact this)
        have hinv2c_ne : invB11 (j11Conj (h_of (e (g₁ * B₀)).1)) ≠ 0 := fun h0 ↦ one_ne_zero (by
          have := congrArg (j11Conj (h_of (e (g₁ * B₀)).1) * ·) h0
          rw [mul_invB11 hch₂_ne, mul_zero] at this; exact this)
        have hu1 : u₁ = v₁ := hsmul_inj (inv_ne_zero (sBimod11_ne_zero _ _))
          (hmul_inj (hh_ne _) hinv2_ne (hsmul_inj (sBimod11_ne_zero _ _) h1_eq))
        have hu2 : u₂ = v₂ := hsmul_inj (inv_ne_zero (sBimod11_ne_zero _ _))
          (hmul_inj (hh_ne _) hinv2c_ne (hsmul_inj (sBimod11_ne_zero _ _) h2_eq))
        subst hu1; subst hu2; rfl
      -- `sig (T_map a) = Function.update (sig a) ⟨P₀, hP₀_sdiff⟩ !(sig a ⟨P₀, hP₀_sdiff⟩)`!
      have hT_sig : ∀ a : All, sig (T_map a) = Function.update (sig a) ⟨P₀, hP₀_sdiff⟩ !(sig a ⟨P₀, hP₀_sdiff⟩) := by
        intro a
        rcases a with ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩
        set x₁ := (e (g * A₀)).1; set x₂ := (e (g * B₀)).1
        set x₁' := (e (g₀ * g * A₀)).1; set x₂' := (e (g₀ * g * B₀)).1
        have hx₁' : clKAct11 hD_neg hD_fund g₀ x₁ = x₁' := by
          change clKAct11 hD_neg hD_fund g₀ (clKAct11 hD_neg hD_fund (g * A₀) (baseX11 hD_neg hD_fund hχ11)) =
            clKAct11 hD_neg hD_fund (g₀ * g * A₀) (baseX11 hD_neg hD_fund hχ11)
          rw [← clKAct11_mul]; congr 1; rw [mul_comm (g * A₀) g₀, mul_assoc]
        have hx₂' : clKAct11 hD_neg hD_fund g₀ x₂ = x₂' := by
          change clKAct11 hD_neg hD_fund g₀ (clKAct11 hD_neg hD_fund (g * B₀) (baseX11 hD_neg hD_fund hχ11)) =
            clKAct11 hD_neg hD_fund (g₀ * g * B₀) (baseX11 hD_neg hD_fund hχ11)
          rw [← clKAct11_mul]; congr 1; rw [mul_comm (g * B₀) g₀, mul_assoc]
        set h₁ := h_of x₁; set h₂ := h_of x₂
        have hh₁_ne : h₁ ≠ 0 := hh_ne x₁; have hh₂_ne : h₂ ≠ 0 := hh_ne x₂
        have hh₁_L : idealProd11 x₁.out.2.1 (R11 x₁.out.1) 𝔭₀.1 = (R11 x₁'.out.1).map (AddMonoidHom.mulRight h₁) :=
          hx₁' ▸ hh_L x₁
        have hh₂_L : idealProd11 x₂.out.2.1 (R11 x₂.out.1) 𝔭₀.1 = (R11 x₂'.out.1).map (AddMonoidHom.mulRight h₂) :=
          hx₂' ▸ hh_L x₂
        have hh₁_c : ∀ z, x₁'.out.2.1 z = h₁ * x₁.out.2.1 z * invB11 h₁ := hx₁' ▸ hh_conj x₁
        have hh₂_c : ∀ z, x₂'.out.2.1 z = h₂ * x₂.out.2.1 z * invB11 h₂ := hx₂' ▸ hh_conj x₂
        have hh₁_n : nrd h₁ * (if x₁'.out.1 then (2 : ℚ) else 1) = (p₀ : ℚ) * (if x₁.out.1 then (2 : ℚ) else 1) :=
          hx₁' ▸ hh_nrd x₁
        have hh₂_n : nrd h₂ * (if x₂'.out.1 then (2 : ℚ) else 1) = (p₀ : ℚ) * (if x₂.out.1 then (2 : ℚ) else 1) :=
          hx₂' ▸ hh_nrd x₂
        set v₁ := (sBimod11 x₁.out.1 x₂.out.1)⁻¹ • u₁
        set v₂ := (sBimod11 x₁.out.1 x₂.out.1)⁻¹ • u₂
        set u₁' := sBimod11 x₁'.out.1 x₂'.out.1 • (h₁ * v₁ * invB11 h₂)
        set u₂' := sBimod11 x₁'.out.1 x₂'.out.1 • (h₁ * v₂ * invB11 (j11Conj h₂))
        set w := x₁.out.2.1 ⟨0, 1⟩ * (v₁ + v₂ * j11)
        set w' := x₁'.out.2.1 ⟨0, 1⟩ * ((sBimod11 x₁'.out.1 x₂'.out.1)⁻¹ • u₁' +
          (sBimod11 x₁'.out.1 x₂'.out.1)⁻¹ • u₂' * j11)
        have hch₂_ne : j11Conj h₂ ≠ 0 := fun h0 ↦ hh₂_ne (by
          have := congrArg j11Conj h0; rwa [j11Conj_invol, map_zero] at this)
        have hinv_ch₂_j : invB11 (j11Conj h₂) * j11 = j11 * invB11 h₂ := by
          have hinv_ch₂ : invB11 (j11Conj h₂) = j11Conj (invB11 h₂) := by
            have hmul : j11Conj h₂ * j11Conj (invB11 h₂) = 1 := by rw [← map_mul, mul_invB11 hh₂_ne, map_one]
            have := congrArg (invB11 (j11Conj h₂) * ·) hmul
            rw [← mul_assoc, invB11_mul hch₂_ne, one_mul, mul_one] at this
            exact this.symm
          rw [hinv_ch₂]
          change ((-1 / 11 : ℚ) • (j11 * invB11 h₂ * j11)) * j11 = j11 * invB11 h₂
          rw [Algebra.smul_mul_assoc, mul_assoc (j11 * invB11 h₂), j11_sq]
          have h1 : (j11 * invB11 h₂) * (⟨-11, 0, 0, 0⟩ : B11) = (-11 : ℚ) • (j11 * invB11 h₂) := by ext <;> simp <;> ring
          rw [h1, smul_smul]; norm_num
        have hw'_eq : w' = h₁ * w * invB11 h₂ := by
          have hv1' : (sBimod11 x₁'.out.1 x₂'.out.1)⁻¹ • u₁' = h₁ * v₁ * invB11 h₂ := by
            dsimp only [u₁']; rw [smul_smul, inv_mul_cancel₀ (sBimod11_ne_zero _ _), one_smul]
          have hv2'j : (sBimod11 x₁'.out.1 x₂'.out.1)⁻¹ • u₂' * j11 = h₁ * (v₂ * j11) * invB11 h₂ := by
            dsimp only [u₂']; rw [smul_smul, inv_mul_cancel₀ (sBimod11_ne_zero _ _), one_smul,
              mul_assoc (h₁ * v₂), hinv_ch₂_j]; simp only [mul_assoc]
          dsimp only [w', w]; rw [hv1', hv2'j, hh₁_c ⟨0, 1⟩]
          rw [← add_mul, ← mul_add, ← mul_assoc (h₁ * x₁.out.2.1 ⟨0, 1⟩ * invB11 h₁),
            ← mul_assoc (h₁ * x₁.out.2.1 ⟨0, 1⟩ * invB11 h₁),
            mul_assoc (h₁ * x₁.out.2.1 ⟨0, 1⟩) (invB11 h₁) h₁, invB11_mul hh₁_ne, mul_one]
          simp only [mul_assoc]
        -- Helper: `p₀ • R11 x.out.1 ⊆ (R11 x'.out.1) * h`!
        have hp₀_sub : ∀ (x : X11 D) (x' : X11 D) (h : B11),
            idealProd11 x.out.2.1 (R11 x.out.1) 𝔭₀.1 = (R11 x'.out.1).map (AddMonoidHom.mulRight h) →
            ∀ r ∈ R11 x.out.1, ∃ s ∈ R11 x'.out.1, (p₀ : ℤ) • r = s * h := by
          intro x x' h hL r hr
          have hp_mem : (p₀ : 𝓞 K) ∈ 𝔭₀.1 := by
            have : Ideal.span {(p₀ : 𝓞 K)} ≤ 𝔭₀.1 := by rw [← h𝔭₀_sq]; exact Ideal.mul_le_left
            exact this (Ideal.subset_span rfl)
          have hmem : r * x.out.2.1 ((p₀ : 𝓞 K) : K) ∈ idealProd11 x.out.2.1 (R11 x.out.1) 𝔭₀.1 :=
            AddSubgroup.subset_closure ⟨r, hr, (p₀ : 𝓞 K), hp_mem, rfl⟩
          rw [hL] at hmem
          obtain ⟨s, hs, hsh⟩ := hmem
          refine ⟨s, hs, ?_⟩
          have hpr : r * x.out.2.1 ((p₀ : 𝓞 K) : K) = (p₀ : ℤ) • r := by
            have hcast : ((p₀ : 𝓞 K) : K) = algebraMap ℚ K (p₀ : ℚ) := by
              change ((p₀ : ℕ) : K) = algebraMap ℚ K (p₀ : ℚ); ext <;> simp
            rw [hcast, AlgHom.commutes, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
            ext <;> simp <;> ring
          rw [← hpr]; exact hsh.symm
        -- Divisibility characterization via `R11`:
        have hdiv_R11 : ∀ (a b : Bool) (y : B11) (Q : ℤ), Q ≠ 0 →
            ((∃ z ∈ bimod11 a b, sBimod11 a b • y = Q • z) ↔
              ∀ r ∈ R11 a, ∃ t ∈ R11 b, r * y = Q • t) := by
          intro a b y Q hQ
          have hQ_q : (Q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hQ
          constructor
          · rintro ⟨z, hz, hy⟩ r hr
            have hzR : r * ((sBimod11 a b)⁻¹ • z) ∈ R11 b :=
              (mem_bimod11_iff_R11_mul a b _).mp (by rwa [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero a b), one_smul]) r hr
            refine ⟨r * ((sBimod11 a b)⁻¹ • z), hzR, ?_⟩
            have hy' : y = (Q : ℚ) • ((sBimod11 a b)⁻¹ • z) := by
              have h1 := congrArg ((sBimod11 a b)⁻¹ • ·) hy
              rw [smul_smul, inv_mul_cancel₀ (sBimod11_ne_zero a b), one_smul,
                ← Int.cast_smul_eq_zsmul ℚ, smul_comm] at h1
              exact h1
            rw [hy', Algebra.mul_smul_comm, Int.cast_smul_eq_zsmul ℚ]
          · intro h
            refine ⟨(Q : ℚ)⁻¹ • (sBimod11 a b • y), ?_, by
              rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_inv_cancel₀ hQ_q, one_smul]⟩
            rw [smul_comm, mem_bimod11_iff_R11_mul]
            intro r hr
            obtain ⟨t, ht, hrt⟩ := h r hr
            rw [Algebra.mul_smul_comm, hrt, ← Int.cast_smul_eq_zsmul ℚ, smul_smul,
              inv_mul_cancel₀ hQ_q, one_smul]
            exact ht
        ext ⟨Q, hQ_sdiff⟩
        have hQ : Q ∈ S_all := (Finset.mem_sdiff.mp hQ_sdiff).1
        have hQ_ne0 : Q ≠ 0 := (GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hQ).isFundamentalDiscr.ne_zero
        by_cases hQP : Q = P₀
        · -- `Q = P₀`: SIGN FLIP!
          rcases hQP.symm with rfl
          rw [Function.update_self]
          simp only [sig, T_map]
          have hiff_flip : (∃ z ∈ bimod11 x₁'.out.1 x₂'.out.1, x₁'.out.2.1 ⟨0, 1⟩ * (u₁' + u₂' * j11) = P₀ • z) ↔
              ¬ (∃ z ∈ bimod11 x₁.out.1 x₂.out.1, x₁.out.2.1 ⟨0, 1⟩ * (u₁ + u₂ * j11) = P₀ • z) := by
            by_cases hp₀2 : p₀ = 2
            · -- Even `P₀ ∈ {-4, 8, -8}`: apply `even_flip_at_P0_11`!
              have hT_a := hT_mem ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩
              have hh₁_bi : sBimod11 x₁'.out.1 x₁.out.1 • h₁ ∈ bimod11 x₁'.out.1 x₁.out.1 :=
                (mem_bimod11_iff_R11_mul _ _ h₁).mpr fun r hr ↦
                  idealProd11_le x₁.out.2.1 (fun α z hz ↦ (mul_mem_R11_iff _ _).mpr
                    (algHom_mem_O11 hD_neg hD_fund _ x₁.out.2.1 x₁.out.2.2 α) z hz) 𝔭₀.1 (hh₁_L ▸ ⟨r, hr, rfl⟩)
              have hh₂_bi : sBimod11 x₂'.out.1 x₂.out.1 • h₂ ∈ bimod11 x₂'.out.1 x₂.out.1 :=
                (mem_bimod11_iff_R11_mul _ _ h₂).mpr fun r hr ↦
                  idealProd11_le x₂.out.2.1 (fun α z hz ↦ (mul_mem_R11_iff _ _).mpr
                    (algHom_mem_O11 hD_neg hD_fund _ x₂.out.2.1 x₂.out.2.2 α) z hz) 𝔭₀.1 (hh₂_L ▸ ⟨r, hr, rfl⟩)
              exact even_flip_at_P0_11 hD_neg hD_fund hP₀ hp₀2 hh₁_ne hh₂_ne hh₁_bi hh₂_bi
                (by simpa [hp₀2] using hh₁_n) (by simpa [hp₀2] using hh₂_n) hh₁_c hh₂_c
                hu₁ hu₂ hT_a.1 hT_a.2.1 hc₁ hc₂ hT_a.2.2.1 hT_a.2.2.2.1
                (by dsimp only [u₁', v₁]; rw [smul_smul, inv_mul_cancel₀ (sBimod11_ne_zero _ _), one_smul,
                    mul_assoc, invB11_mul hh₂_ne, mul_one])
                (by dsimp only [u₂', v₂]; rw [← Algebra.smul_mul_assoc, smul_smul,
                    inv_mul_cancel₀ (sBimod11_ne_zero _ _), one_smul, mul_assoc (h₁ * _), hinv_ch₂_j,
                    mul_assoc, mul_assoc j11, invB11_mul hh₂_ne, mul_one, mul_assoc h₁, Algebra.smul_mul_assoc])
                hn₁' hn₂' hT_a.2.2.2.2.1 hT_a.2.2.2.2.2 hn₁_sum (hp₀2 ▸ hp₀_ndvd)
            · -- Odd `P₀`: our 6-line `D' • (r * (δ₁' * (v₁' - v₂' * j11))) ∈ p₀ • R11` proof + `odd_gluing_exists_sign_11`!
              have hP₀_abs : P₀.natAbs = p₀ := by
                have hP₀_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP₀
                rcases TauCeti.Multiquadratic.isPrimeDiscriminant_iff.mp hP₀_pd with h1 | h2
                · exfalso
                  rcases TauCeti.Multiquadratic.isEvenPrimeDiscriminant_iff.mp h1 with rfl | rfl | rfl <;>
                    exact hp₀2 (by
                      obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP₀_pd
                      have hp_dvd : p₀ ∣ 8 := by
                        have h1' : p₀ ∣ p₀ ^ kP := dvd_pow_self p₀ (by omega)
                        rw [← hkP_eq] at h1'; exact dvd_trans h1' (by norm_num)
                      exact ((Nat.dvd_prime Nat.prime_two).mp (hp₀_prime.dvd_of_dvd_pow (show p₀ ∣ 2 ^ 3 from hp_dvd))).resolve_left hp₀_prime.ne_one)
                · obtain ⟨q, hq_prime, _, rfl⟩ := h2
                  have h1 := TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs q
                  obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP₀_pd
                  have : p₀ ∣ (TauCeti.Multiquadratic.oddPrimeDiscriminant q).natAbs := by
                    rw [hkP_eq]; exact dvd_pow_self p₀ (by omega)
                  rw [h1] at this
                  rw [h1, ((Nat.dvd_prime hq_prime).mp this).resolve_left hp₀_prime.ne_one]
              -- Core 6-line lemma: if `u₁ + s • (u₂ * j11)` glues at `P₀`, then `u₁' + (-s) • (u₂' * j11)` glues at `P₀`!
              have hflip_step : ∀ (s : ℤ),
                  (∃ z ∈ bimod11 x₁.out.1 x₂.out.1, x₁.out.2.1 ⟨0, 1⟩ * (u₁ + s • (u₂ * j11)) = P₀ • z) →
                  (∃ z ∈ bimod11 x₁'.out.1 x₂'.out.1, x₁'.out.2.1 ⟨0, 1⟩ * (u₁' + (-s) • (u₂' * j11)) = P₀ • z) := by
                intro s hs_glue
                -- `D = P₀ * D'` with `IsCoprime D' P₀`!
                set D' := ∏ R ∈ S_all.erase P₀, R
                have hPD' : P₀ * D' = D := by
                  rw [Finset.mul_prod_erase S_all (fun x ↦ x) hP₀, GrossGenus.primeDiscrsOf_prod hD_fund]
                have hcop_D' : IsCoprime D' P₀ := by
                  refine IsCoprime.prod_left fun R hR ↦ ?_
                  exact GrossGenus.isCoprime_of_mem_primeDiscrsOf hD_fund
                    (Finset.mem_of_mem_erase hR) hP₀ (Finset.ne_of_mem_erase hR)
                -- Note `δK ∈ 𝔭₀.1`:
                have hδ_int : IsIntegral ℤ (⟨0, 1⟩ : K) := by
                  rw [mem_O_K_iff_exists_int hD_neg hD_fund]
                  refine ⟨-D, 2, ?_⟩
                  change (⟨0, 1⟩ : K) = ⟨((-D : ℤ) : ℚ), 0⟩ + ⟨(2 : ℚ), 0⟩ * omegaD D
                  apply QuadraticAlgebra.ext
                  · simp only [omegaD, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul]; push_cast; ring
                  · simp only [omegaD, QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul]; ring
                let δK : 𝓞 K := ⟨⟨0, 1⟩, hδ_int⟩
                have hδK_mem : δK ∈ 𝔭₀.1 := by
                  have hsq : δK * δK = (D : 𝓞 K) := by
                    apply Subtype.ext; change (⟨0, 1⟩ : K) * ⟨0, 1⟩ = ⟨(D : ℚ), 0⟩; ext <;> simp
                  have hD_mem : (D : 𝓞 K) ∈ 𝔭₀.1 := by
                    have hp_dvd_D' : (p₀ : ℤ) ∣ D := by rw [← hP₀_abs]; exact Int.natAbs_dvd.mpr hP₀_dvd_D
                    obtain ⟨q, hq⟩ := hp_dvd_D'
                    have h1 : (D : 𝓞 K) = (p₀ : 𝓞 K) * (q : 𝓞 K) := by exact_mod_cast hq
                    rw [h1]
                    have hp_mem : (p₀ : 𝓞 K) ∈ 𝔭₀.1 := by
                      have : Ideal.span {(p₀ : 𝓞 K)} ≤ 𝔭₀.1 := by rw [← h𝔭₀_sq]; exact Ideal.mul_le_left
                      exact this (Ideal.subset_span rfl)
                    exact 𝔭₀.1.mul_mem_right _ hp_mem
                  rcases h𝔭₀_prime.mem_or_mem (hsq.symm ▸ hD_mem) with h | h <;> exact h
                obtain ⟨z, hz, hz_eq⟩ := hs_glue
                set zs := (sBimod11 x₁.out.1 x₂.out.1)⁻¹ • z
                have hzs_R : ∀ r ∈ R11 x₁.out.1, r * zs ∈ R11 x₂.out.1 :=
                  (mem_bimod11_iff_R11_mul _ _ zs).mp (by rwa [smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero _ _), one_smul])
                -- `D' • (v₁ + s • (v₂ * j11)) = δ₁ * zs`:
                have hD'_eq : D' • (v₁ + s • (v₂ * j11)) = x₁.out.2.1 ⟨0, 1⟩ * zs := by
                  have h1 : x₁.out.2.1 ⟨0, 1⟩ * (v₁ + s • (v₂ * j11)) = P₀ • zs := by
                    have h2 := congrArg ((sBimod11 x₁.out.1 x₂.out.1)⁻¹ • ·) hz_eq
                    rw [← Algebra.mul_smul_comm, smul_add,
                      smul_comm ((sBimod11 x₁.out.1 x₂.out.1)⁻¹ : ℚ) s,
                      smul_comm ((sBimod11 x₁.out.1 x₂.out.1)⁻¹ : ℚ) P₀,
                      ← Algebra.smul_mul_assoc] at h2
                    exact h2
                  have h2 := congrArg (x₁.out.2.1 ⟨0, 1⟩ * ·) h1
                  rw [← mul_assoc, phi_delta_sq x₁.out.2.1, ← Int.cast_smul_eq_zsmul ℚ P₀,
                    Algebra.mul_smul_comm] at h2
                  have h3 : ((D : ℚ) : B11) * (v₁ + s • (v₂ * j11)) = (P₀ : ℚ) • (D' • (v₁ + s • (v₂ * j11))) := by
                    rw [Int.cast_smul_eq_zsmul ℚ, ← mul_zsmul, hPD', ← Int.cast_smul_eq_zsmul ℚ]
                    ext <;> simp <;> ring
                  rw [h3] at h2
                  have hP₀_q : (P₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hQ_ne0
                  have h4 := congrArg ((P₀ : ℚ)⁻¹ • ·) h2
                  rw [smul_smul, smul_smul, inv_mul_cancel₀ hP₀_q, one_smul, one_smul] at h4
                  exact h4
                -- Now use `hdiv_R11`: show `∀ r ∈ R11 x₁'.out.1, ∃ t ∈ R11 x₂'.out.1, r * w'_flip = P₀ • t`!
                set v₁' := (sBimod11 x₁'.out.1 x₂'.out.1)⁻¹ • u₁'
                set v₂' := (sBimod11 x₁'.out.1 x₂'.out.1)⁻¹ • u₂'
                set w'_flip := x₁'.out.2.1 ⟨0, 1⟩ * (v₁' + (-s) • (v₂' * j11))
                have hw'_flip_s : sBimod11 x₁'.out.1 x₂'.out.1 • w'_flip =
                    x₁'.out.2.1 ⟨0, 1⟩ * (u₁' + (-s) • (u₂' * j11)) := by
                  dsimp only [w'_flip, v₁', v₂']
                  rw [← Algebra.mul_smul_comm, smul_add, smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero _ _), one_smul,
                    smul_comm (sBimod11 x₁'.out.1 x₂'.out.1 : ℚ) (-s), ← Algebra.smul_mul_assoc, smul_smul,
                    mul_inv_cancel₀ (sBimod11_ne_zero _ _), one_smul]
                rw [← hw'_flip_s, hdiv_R11 _ _ w'_flip P₀ hQ_ne0]
                intro r hr
                -- First, `r * w'_flip ∈ R11 x₂'.out.1`:
                have hT_a := hT_mem ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩
                have hrw'_mem : r * w'_flip ∈ R11 x₂'.out.1 := by
                  have hδ₁'_O11 : x₁'.out.2.1 ⟨0, 1⟩ ∈ O11 x₁'.out.1 := by
                    have h2ω : (2 : ℤ) • x₁'.out.2.1 (omegaD D) - (D : B11) = x₁'.out.2.1 ⟨0, 1⟩ := by
                      have := congrArg x₁'.out.2.1 (two_smul_omegaD_sub_D (D := D))
                      rw [map_sub, map_smul] at this
                      have hD_map : x₁'.out.2.1 ((D : ℚ) : K) = (D : B11) := by
                        change x₁'.out.2.1 (algebraMap ℚ K (D : ℚ)) = (D : B11); rw [AlgHom.commutes]; ext <;> simp
                      rw [hD_map] at this; exact_mod_cast this
                    rw [← h2ω]; exact (O11 x₁'.out.1).sub_mem ((O11 x₁'.out.1).zsmul_mem x₁'.out.2.2 2) (intCast_mem _ D)
                  have hbi : sBimod11 x₁'.out.1 x₂'.out.1 • w'_flip ∈ bimod11 x₁'.out.1 x₂'.out.1 := by
                    rw [hw'_flip_s]
                    exact O11_mul_bimod11 _ _ hδ₁'_O11 ((bimod11 _ _).add_mem hT_a.1
                      ((bimod11 _ _).zsmul_mem (bimod11_mul_O11 _ _ hT_a.2.1 (j11_mem_O11 _)) (-s)))
                  exact (mem_bimod11_iff_R11_mul _ _ w'_flip).mp hbi r hr
                -- Second, `D' • (r * w'_flip) ∈ P₀ • R11 x₂'.out.1`!
                have hD'_div : ∃ t' ∈ R11 x₂'.out.1, D' • (r * w'_flip) = P₀ • t' := by
                  -- `(r * h₁) * δ₁ ∈ idealProd11 x₁ (R11 x₁) (𝔭₀ * 𝔭₀) = p₀ • R11 x₁`!
                  have hrh₁ : r * h₁ ∈ idealProd11 x₁.out.2.1 (R11 x₁.out.1) 𝔭₀.1 := hh₁_L ▸ ⟨r, hr, rfl⟩
                  have hrh₁δ : (r * h₁) * x₁.out.2.1 ⟨0, 1⟩ ∈ idealProd11 x₁.out.2.1 (R11 x₁.out.1) (𝔭₀.1 * 𝔭₀.1) := by
                    rw [← idealProd11_mul_ideal]
                    exact AddSubgroup.subset_closure ⟨r * h₁, hrh₁, δK, hδK_mem, rfl⟩
                  rw [h𝔭₀_sq, show Ideal.span {(p₀ : 𝓞 K)} = Ideal.span {((p₀ : ℤ) : 𝓞 K)} by simp,
                    idealProd11_span_int x₁.out.2.1 (R11 x₁.out.1)
                      (fun α z hz ↦ (mul_mem_R11_iff _ _).mpr (algHom_mem_O11 hD_neg hD_fund _ x₁.out.2.1 x₁.out.2.2 α) z hz) (p₀ : ℤ)] at hrh₁δ
                  obtain ⟨r₀, hr₀, hr₀_eq⟩ := hrh₁δ
                  have hrh₁δ_eq : (r * h₁) * x₁.out.2.1 ⟨0, 1⟩ = (p₀ : ℤ) • r₀ := by
                    rw [← hr₀_eq]; change (((p₀ : ℤ) : B11) * r₀) = (p₀ : ℤ) • r₀
                    rw [← Int.cast_smul_eq_zsmul ℚ]; ext <;> simp
                  -- `(r₀ * zs) * δ₂ ∈ idealProd11 x₂ (R11 x₂) 𝔭₀ = (R11 x₂') * h₂`!
                  have hr₀zδ : (r₀ * zs) * x₂.out.2.1 ⟨0, 1⟩ ∈ (R11 x₂'.out.1).map (AddMonoidHom.mulRight h₂) := by
                    rw [← hh₂_L]
                    exact AddSubgroup.subset_closure ⟨r₀ * zs, hzs_R r₀ hr₀, δK, hδK_mem, rfl⟩
                  obtain ⟨s', hs', hs'_eq⟩ := hr₀zδ
                  -- Compute `D' • (r * w'_flip) = (p₀ : ℤ) • s'`!
                  have hw'_calc : w'_flip = h₁ * ((v₁ + s • (v₂ * j11)) * x₂.out.2.1 ⟨0, 1⟩) * invB11 h₂ := by
                    have hv1' : v₁' = h₁ * v₁ * invB11 h₂ := by
                      dsimp only [v₁', u₁']; rw [smul_smul, inv_mul_cancel₀ (sBimod11_ne_zero _ _), one_smul]
                    have hv2'j : v₂' * j11 = h₁ * (v₂ * j11) * invB11 h₂ := by
                      dsimp only [v₂', u₂']; rw [smul_smul, inv_mul_cancel₀ (sBimod11_ne_zero _ _), one_smul,
                        mul_assoc (h₁ * v₂), hinv_ch₂_j]; simp only [mul_assoc]
                    have h1 : x₁.out.2.1 ⟨0, 1⟩ * (v₁ + (-s) • (v₂ * j11)) =
                        (v₁ + s • (v₂ * j11)) * x₂.out.2.1 ⟨0, 1⟩ := by
                      have hc1v : x₁.out.2.1 ⟨0, 1⟩ * v₁ = v₁ * x₂.out.2.1 ⟨0, 1⟩ := by
                        simp only [v₁, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hc₁]
                      have hc2v : x₁.out.2.1 ⟨0, 1⟩ * (v₂ * j11) = -(v₂ * j11 * x₂.out.2.1 ⟨0, 1⟩) := by
                        simp only [v₂, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_mul, smul_neg, hc₂]
                      rw [mul_add, add_mul, ← Int.cast_smul_eq_zsmul ℚ (-s), ← Int.cast_smul_eq_zsmul ℚ s,
                        Algebra.mul_smul_comm ((-s : ℤ) : ℚ), Algebra.smul_mul_assoc (s : ℚ), hc1v, hc2v]
                      simp only [Int.cast_neg, neg_smul, smul_neg, neg_neg]
                    dsimp only [w'_flip]
                    rw [hv1', hv2'j, hh₁_c ⟨0, 1⟩, ← h1]
                    rw [← Int.cast_smul_eq_zsmul ℚ (-s), ← Int.cast_smul_eq_zsmul ℚ (-s),
                      ← Algebra.smul_mul_assoc ((-s : ℤ) : ℚ) _ (invB11 h₂),
                      ← Algebra.mul_smul_comm ((-s : ℤ) : ℚ) h₁,
                      ← add_mul, ← mul_add, ← mul_assoc (h₁ * x₁.out.2.1 ⟨0, 1⟩ * invB11 h₁),
                      ← mul_assoc (h₁ * x₁.out.2.1 ⟨0, 1⟩ * invB11 h₁),
                      mul_assoc (h₁ * x₁.out.2.1 ⟨0, 1⟩) (invB11 h₁) h₁, invB11_mul hh₁_ne, mul_one]
                    simp only [mul_assoc]
                  have htot : D' • (r * w'_flip) = (p₀ : ℤ) • s' := by
                    calc D' • (r * w'_flip)
                        = r * (h₁ * (D' • (v₁ + s • (v₂ * j11))) * x₂.out.2.1 ⟨0, 1⟩ * invB11 h₂) := by
                            rw [hw'_calc, ← Int.cast_smul_eq_zsmul ℚ D', ← Int.cast_smul_eq_zsmul ℚ D',
                              ← Algebra.mul_smul_comm (D' : ℚ) r,
                              ← Algebra.smul_mul_assoc (D' : ℚ) _ (invB11 h₂),
                              ← Algebra.mul_smul_comm (D' : ℚ) h₁,
                              ← Algebra.smul_mul_assoc (D' : ℚ) _ (x₂.out.2.1 ⟨0, 1⟩)]
                            simp only [mul_assoc]
                      _ = ((r * h₁) * x₁.out.2.1 ⟨0, 1⟩) * zs * x₂.out.2.1 ⟨0, 1⟩ * invB11 h₂ := by
                            rw [hD'_eq]; simp only [mul_assoc]
                      _ = (p₀ : ℤ) • (((r₀ * zs) * x₂.out.2.1 ⟨0, 1⟩) * invB11 h₂) := by
                            rw [hrh₁δ_eq]; simp only [smul_mul_assoc, mul_assoc]
                      _ = (p₀ : ℤ) • s' := by
                            rw [← show s' * h₂ = (r₀ * zs) * x₂.out.2.1 ⟨0, 1⟩ from hs'_eq,
                              mul_assoc, mul_invB11 hh₂_ne, mul_one]
                  rcases Int.natAbs_eq P₀ with hP_eq | hP_eq
                  · exact ⟨s', hs', by rw [hP_eq, hP₀_abs]; exact htot⟩
                  · exact ⟨-s', (R11 x₂'.out.1).neg_mem hs', by rw [hP_eq, hP₀_abs, neg_smul, smul_neg, neg_neg]; exact htot⟩
                obtain ⟨t', ht', ht'_eq⟩ := hD'_div
                obtain ⟨α, β, hαβ⟩ := hcop_D'
                refine ⟨α • t' + β • (r * w'_flip), (R11 x₂'.out.1).add_mem
                  ((R11 x₂'.out.1).zsmul_mem ht' α) ((R11 x₂'.out.1).zsmul_mem hrw'_mem β), ?_⟩
                calc r * w'_flip = (1 : ℤ) • (r * w'_flip) := (one_zsmul _).symm
                  _ = (α * D' + β * P₀) • (r * w'_flip) := by rw [hαβ]
                  _ = α • (D' • (r * w'_flip)) + β • (P₀ • (r * w'_flip)) := by
                      rw [add_zsmul, mul_zsmul (r * w'_flip) α D', mul_zsmul (r * w'_flip) β P₀]
                  _ = α • (P₀ • t') + β • (P₀ • (r * w'_flip)) := by rw [ht'_eq]
                  _ = P₀ • (α • t' + β • (r * w'_flip)) := by rw [smul_add, smul_comm α P₀, smul_comm β P₀]
              -- Combine `hflip_step` with `odd_gluing_exists_sign_11`!
              have hT_a := hT_mem ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩
              obtain ⟨ε, hε, hε_uniq⟩ := odd_gluing_exists_sign_11 hD_neg hD_fund hP₀ hp₀2 hp₀_ne11
                hu₁ hu₂ hc₁ hc₂ hn₁' hn₂' hn₁_sum hp₀_ndvd
              obtain ⟨ε', hε', hε'_uniq⟩ := odd_gluing_exists_sign_11 hD_neg hD_fund hP₀ hp₀2 hp₀_ne11
                hT_a.1 hT_a.2.1 hT_a.2.2.1 hT_a.2.2.2.1 hT_a.2.2.2.2.1 hT_a.2.2.2.2.2 hn₁_sum hp₀_ndvd
              constructor
              · intro h1' h1
                have hneg1' := hflip_step 1 (by simpa using h1)
                have hT_true : true = ε' := hε'_uniq true (by simpa [u₁', u₂', v₁, v₂] using h1')
                have hT_false : false = ε' := hε'_uniq false (by simpa [u₁', u₂', v₁, v₂] using hneg1')
                exact Bool.noConfusion (hT_true.trans hT_false.symm)
              · intro hnot1
                have hε_false : ε = false := by
                  cases ε
                  · rfl
                  · exact absurd (by simpa using hε) hnot1
                have hneg1 : ∃ z ∈ bimod11 x₁.out.1 x₂.out.1,
                    x₁.out.2.1 ⟨0, 1⟩ * (u₁ + (-1 : ℤ) • (u₂ * j11)) = P₀ • z := by
                  rw [hε_false] at hε; simpa using hε
                simpa using hflip_step (-1) hneg1
          rw [Bool.eq_not_iff, ne_eq, decide_eq_decide]
          have hnot : ∀ {P Q : Prop}, (P ↔ ¬ Q) → ¬ (P ↔ Q) := fun {P Q} h hPQ ↦ by
            have hnq : ¬ Q := fun hq ↦ h.mp (hPQ.mpr hq) hq
            exact hnq (hPQ.mp (h.mpr hnq))
          exact hnot hiff_flip
        · -- `Q ≠ P₀`: UNIFORM 10-LINE PRESERVATION PROOF!
          have hne_sub : (⟨Q, hQ_sdiff⟩ : ↥S_notT) ≠ ⟨P₀, hP₀_sdiff⟩ := fun h ↦ hQP (congrArg Subtype.val h)
          rw [Function.update_of_ne hne_sub]
          simp only [sig, T_map]
          have hcop_p₀Q : IsCoprime (p₀ : ℤ) Q := by
            have hcop_PQ : IsCoprime P₀ Q := GrossGenus.isCoprime_of_mem_primeDiscrsOf hD_fund hP₀ hQ (Ne.symm hQP)
            obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant
              (GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP₀)
            have hp_dvd_P : (p₀ : ℤ) ∣ P₀ := by
              have h1 : p₀ ∣ P₀.natAbs := by rw [hkP_eq]; exact dvd_pow_self p₀ (by omega)
              exact Int.natCast_dvd.mpr h1
            obtain ⟨a, b, hab⟩ := hcop_PQ
            obtain ⟨c, hc⟩ := hp_dvd_P
            exact ⟨a * c, b, by rw [hc] at hab; linear_combination hab⟩
          -- Rewrite both sides via `hdiv_R11`:
          have hw_s : sBimod11 x₁.out.1 x₂.out.1 • w = x₁.out.2.1 ⟨0, 1⟩ * (u₁ + u₂ * j11) := by
            dsimp only [w, v₁, v₂]
            rw [← Algebra.mul_smul_comm, smul_add, smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero _ _), one_smul,
              ← Algebra.smul_mul_assoc, smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero _ _), one_smul]
          have hw'_s : sBimod11 x₁'.out.1 x₂'.out.1 • w' = x₁'.out.2.1 ⟨0, 1⟩ * (u₁' + u₂' * j11) := by
            dsimp only [w']
            rw [← Algebra.mul_smul_comm, smul_add, smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero _ _), one_smul,
              ← Algebra.smul_mul_assoc, smul_smul, mul_inv_cancel₀ (sBimod11_ne_zero _ _), one_smul]
          have hT_a := hT_mem ⟨⟨g, hg⟩, ⟨⟨u₁, u₂⟩, hu₁, hu₂, hc₁, hc₂, hn₁', hn₂'⟩⟩
          have hδ_O11 : ∀ (i : Bool) (φ : Emb11 D i), φ.1 ⟨0, 1⟩ ∈ O11 i := fun i φ ↦ by
            have h2ω : (2 : ℤ) • φ.1 (omegaD D) - (D : B11) = φ.1 ⟨0, 1⟩ := by
              have := congrArg φ.1 (two_smul_omegaD_sub_D (D := D))
              rw [map_sub, map_smul] at this
              have hD_map : φ.1 ((D : ℚ) : K) = (D : B11) := by
                change φ.1 (algebraMap ℚ K (D : ℚ)) = (D : B11); rw [AlgHom.commutes]; ext <;> simp
              rw [hD_map] at this; exact_mod_cast this
            rw [← h2ω]; exact (O11 i).sub_mem ((O11 i).zsmul_mem φ.2 2) (intCast_mem _ D)
          have hw_R : ∀ r ∈ R11 x₁.out.1, r * w ∈ R11 x₂.out.1 :=
            (mem_bimod11_iff_R11_mul _ _ w).mp (by
              rw [hw_s]; exact O11_mul_bimod11 _ _ (hδ_O11 _ _)
                ((bimod11 _ _).add_mem hu₁ (bimod11_mul_O11 _ _ hu₂ (j11_mem_O11 _))))
          have hw'_R : ∀ r ∈ R11 x₁'.out.1, r * w' ∈ R11 x₂'.out.1 :=
            (mem_bimod11_iff_R11_mul _ _ w').mp (by
              rw [hw'_s]; exact O11_mul_bimod11 _ _ (hδ_O11 _ _)
                ((bimod11 _ _).add_mem hT_a.1 (bimod11_mul_O11 _ _ hT_a.2.1 (j11_mem_O11 _))))
          have hiff_Q : (∃ z ∈ bimod11 x₁'.out.1 x₂'.out.1, x₁'.out.2.1 ⟨0, 1⟩ * (u₁' + u₂' * j11) = Q • z) ↔
              (∃ z ∈ bimod11 x₁.out.1 x₂.out.1, x₁.out.2.1 ⟨0, 1⟩ * (u₁ + u₂ * j11) = Q • z) := by
            rw [← hw'_s, ← hw_s, hdiv_R11 _ _ w' Q hQ_ne0, hdiv_R11 _ _ w Q hQ_ne0]
            obtain ⟨α, β, hαβ⟩ := hcop_p₀Q
            constructor
            · intro h' r₀ hr₀
              obtain ⟨r, hr, hpr₀⟩ := hp₀_sub x₁ x₁' h₁ hh₁_L r₀ hr₀
              obtain ⟨t', ht', hrt'⟩ := h' r hr
              have ht'h₂ : t' * h₂ ∈ R11 x₂.out.1 :=
                idealProd11_le x₂.out.2.1 (fun α z hz ↦ (mul_mem_R11_iff _ _).mpr
                  (algHom_mem_O11 hD_neg hD_fund _ x₂.out.2.1 x₂.out.2.2 α) z hz) 𝔭₀.1 (hh₂_L ▸ ⟨t', ht', rfl⟩)
              have hp_eq : (p₀ : ℤ) • (r₀ * w) = Q • (t' * h₂) := by
                calc (p₀ : ℤ) • (r₀ * w) = ((p₀ : ℤ) • r₀) * w := (smul_mul_assoc _ _ _).symm
                  _ = (r * h₁) * w := by rw [hpr₀]
                  _ = (r * (h₁ * w * invB11 h₂)) * h₂ := by
                      simp only [mul_assoc, invB11_mul hh₂_ne, mul_one]
                  _ = (r * w') * h₂ := by rw [hw'_eq]
                  _ = (Q • t') * h₂ := by rw [hrt']
                  _ = Q • (t' * h₂) := smul_mul_assoc _ _ _
              refine ⟨α • (t' * h₂) + β • (r₀ * w), (R11 x₂.out.1).add_mem
                ((R11 x₂.out.1).zsmul_mem ht'h₂ α) ((R11 x₂.out.1).zsmul_mem (hw_R r₀ hr₀) β), ?_⟩
              calc r₀ * w = (1 : ℤ) • (r₀ * w) := (one_zsmul _).symm
                _ = (α * (p₀ : ℤ) + β * Q) • (r₀ * w) := by rw [hαβ]
                _ = α • ((p₀ : ℤ) • (r₀ * w)) + β • (Q • (r₀ * w)) := by
                    rw [add_zsmul, mul_zsmul (r₀ * w) α (p₀ : ℤ), mul_zsmul (r₀ * w) β Q]
                _ = α • (Q • (t' * h₂)) + β • (Q • (r₀ * w)) := by rw [hp_eq]
                _ = Q • (α • (t' * h₂) + β • (r₀ * w)) := by rw [smul_add, smul_comm α Q, smul_comm β Q]
            · intro h r hr
              have hrh₁ : r * h₁ ∈ R11 x₁.out.1 :=
                idealProd11_le x₁.out.2.1 (fun α z hz ↦ (mul_mem_R11_iff _ _).mpr
                  (algHom_mem_O11 hD_neg hD_fund _ x₁.out.2.1 x₁.out.2.2 α) z hz) 𝔭₀.1 (hh₁_L ▸ ⟨r, hr, rfl⟩)
              obtain ⟨t, ht, hrt⟩ := h (r * h₁) hrh₁
              obtain ⟨s, hs, hpt⟩ := hp₀_sub x₂ x₂' h₂ hh₂_L t ht
              have hp_eq : (p₀ : ℤ) • (r * w') = Q • s := by
                have h1 : ((p₀ : ℤ) • (r * w')) * h₂ = (Q • s) * h₂ := by
                  calc ((p₀ : ℤ) • (r * w')) * h₂ = (p₀ : ℤ) • ((r * w') * h₂) := smul_mul_assoc _ _ _
                    _ = (p₀ : ℤ) • ((r * h₁) * w) := by rw [hw'_eq]; simp only [mul_assoc, invB11_mul hh₂_ne, mul_one]
                    _ = (p₀ : ℤ) • (Q • t) := by rw [hrt]
                    _ = Q • ((p₀ : ℤ) • t) := smul_comm _ _ _
                    _ = Q • (s * h₂) := by rw [hpt]
                    _ = (Q • s) * h₂ := (smul_mul_assoc _ _ _).symm
                have h2 := congrArg (· * invB11 h₂) h1
                rwa [mul_assoc, mul_assoc, mul_invB11 hh₂_ne, mul_one, mul_one] at h2
              refine ⟨α • s + β • (r * w'), (R11 x₂'.out.1).add_mem
                ((R11 x₂'.out.1).zsmul_mem hs α) ((R11 x₂'.out.1).zsmul_mem (hw'_R r hr) β), ?_⟩
              calc r * w' = (1 : ℤ) • (r * w') := (one_zsmul _).symm
                _ = (α * (p₀ : ℤ) + β * Q) • (r * w') := by rw [hαβ]
                _ = α • ((p₀ : ℤ) • (r * w')) + β • (Q • (r * w')) := by
                    rw [add_zsmul, mul_zsmul (r * w') α (p₀ : ℤ), mul_zsmul (r * w') β Q]
                _ = α • (Q • s) + β • (Q • (r * w')) := by rw [hp_eq]
                _ = Q • (α • s + β • (r * w')) := by rw [smul_add, smul_comm α Q, smul_comm β Q]
          simp only [decide_eq_decide]
          exact hiff_Q
      -- Apply `Finset.card_le_card_of_injOn T_map`!
      refine Finset.card_le_card_of_injOn T_map (fun a ha ↦ ?_) (fun a _ b _ h ↦ hT_inj h)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [hT_sig a, ha]
    -- From `hflip_le`, EVERY signature `σ : ↥S_notT → Bool` has the SAME fiber cardinality!
    have hflip_eq : ∀ (P₀ : ↥S_notT) (σ : ↥S_notT → Bool),
        (Finset.univ.filter (fun a : All ↦ sig a = σ)).card =
          (Finset.univ.filter (fun a : All ↦ sig a = Function.update σ P₀ !(σ P₀))).card := by
      intro P₀ σ
      refine le_antisymm (hflip_le P₀ σ) ?_
      have h2 := hflip_le P₀ (Function.update σ P₀ !(σ P₀))
      have hupd : Function.update (Function.update σ P₀ !(σ P₀)) P₀ (Bool.not ((Function.update σ P₀ !(σ P₀)) P₀)) = σ := by
        ext Q; by_cases hQ : Q = P₀
        · subst hQ; simp
        · simp [hQ]
      rwa [hupd] at h2
    have hall_eq : ∀ σ : ↥S_notT → Bool,
        (Finset.univ.filter (fun a : All ↦ sig a = σ)).card =
          (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card := by
      intro σ
      have hind : ∀ (n : ℕ) (σ : ↥S_notT → Bool),
          (Finset.univ.filter (fun P : ↥S_notT ↦ σ P = false)).card = n →
          (Finset.univ.filter (fun a : All ↦ sig a = σ)).card =
            (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card := by
        intro n
        induction n with
        | zero =>
          intro σ h0
          have hσ : σ = fun _ ↦ true := by
            ext P; cases hP : σ P
            · exfalso
              have hpos : 0 < (Finset.univ.filter (fun P : ↥S_notT ↦ σ P = false)).card :=
                Finset.card_pos.mpr ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩⟩
              omega
            · rfl
          rw [hσ]
        | succ k ih =>
          intro σ hk
          obtain ⟨P₀, hP₀_mem⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun P : ↥S_notT ↦ σ P = false)).card)
          have hP₀_f : σ P₀ = false := (Finset.mem_filter.mp hP₀_mem).2
          rw [hflip_eq P₀ σ]
          refine ih (Function.update σ P₀ !(σ P₀)) ?_
          have hfilt : Finset.univ.filter (fun P : ↥S_notT ↦ (Function.update σ P₀ !(σ P₀)) P = false) =
              (Finset.univ.filter (fun P : ↥S_notT ↦ σ P = false)).erase P₀ := by
            ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            by_cases hP : P = P₀
            · subst hP; simp [hP₀_f]
            · simp [hP]
          rw [hfilt, Finset.card_erase_of_mem hP₀_mem, hk]; omega
      exact hind _ σ rfl
    -- Total cardinality `Fintype.card All = 2^|S_notT| * |{sig = all true}|`:
    have hcard_All_1 : Fintype.card All =
        2 ^ S_notT.card * (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card := by
      have hpart : Fintype.card All = ∑ σ : ↥S_notT → Bool, (Finset.univ.filter (fun a : All ↦ sig a = σ)).card := by
        rw [← Finset.card_univ, Finset.card_eq_sum_ones,
          ← Finset.sum_fiberwise_of_maps_to (f := fun _ : All ↦ (1 : ℕ)) (g := sig) (fun _ _ ↦ Finset.mem_univ _)]
        simp only [Finset.card_eq_sum_ones]
      rw [hpart]
      simp_rw [hall_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe, smul_eq_mul]
    have hcard_All_2 : Fintype.card All =
        G2.card * ((Nat.card (𝓞 K)ˣ) ^ 2 * GrossGenus.idealClassCount C₁ n₁ * GrossGenus.idealClassCount C₂ n₂) := by
      rw [Fintype.card_sigma]
      have h1 : ∀ g : ↥G2, Fintype.card ↥(Uset g.1) =
          (Nat.card (𝓞 K)ˣ) ^ 2 * GrossGenus.idealClassCount C₁ n₁ * GrossGenus.idealClassCount C₂ n₂ := by
        intro g
        rw [← hUset_card g.1 g.2, Set.ncard_eq_toFinset_card _ (hUset_fin g.1), ← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ (hUset_fin g.1).mem_toFinset.symm)
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    -- Put it together in `ℂ`!
    have hT_le_S : T.card ≤ S_all.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hS_pos : 1 ≤ S_all.card := by
      by_contra h0
      have hempty : S_all = ∅ := Finset.card_eq_zero.mp (by omega)
      have hprod1 := GrossGenus.primeDiscrsOf_prod hD_fund
      rw [show GrossGenus.primeDiscrsOf hD_fund = ∅ from hempty, Finset.prod_empty] at hprod1
      omega
    have hS_notT_card : S_notT.card = S_all.card - T.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have hnat_eq : 2 ^ S_notT.card *
        (∑ g ∈ G2, (GluingSet11 (e (g * A₀)).1.out.2 (e (g * B₀)).1.out.2 n₁ n₂).ncard) =
        2 ^ (S_all.card - 1) * ((Nat.card (𝓞 K)ˣ) ^ 2 *
          GrossGenus.idealClassCount C₁ n₁ * GrossGenus.idealClassCount C₂ n₂) := by
      rw [hsum_eq_filter, ← hcard_All_1, hcard_All_2, hG2_card]
    have hc_eq : (2 : ℂ) ^ (S_notT.card : ℤ) *
        (∑ g ∈ G2, ((GluingSet11 (e (g * A₀)).1.out.2 (e (g * B₀)).1.out.2 n₁ n₂).ncard : ℂ)) =
        (2 : ℂ) ^ ((S_all.card - 1 : ℕ) : ℤ) *
          ((Nat.card (𝓞 K)ˣ : ℂ) ^ 2 *
            (GrossGenus.idealClassCount C₁ n₁ : ℂ) * (GrossGenus.idealClassCount C₂ n₂ : ℂ)) := by
      simp only [zpow_natCast]
      exact_mod_cast hnat_eq
    have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
    have hpow_eq : (2 : ℂ) * (2 : ℂ) ^ ((S_all.card - 1 : ℕ) : ℤ) / (2 : ℂ) ^ (S_notT.card : ℤ) =
        (2 : ℂ) ^ T.card := by
      have h21 : (2 : ℂ) * (2 : ℂ) ^ ((S_all.card - 1 : ℕ) : ℤ) =
          (2 : ℂ) ^ (1 + ((S_all.card - 1 : ℕ) : ℤ)) := by
        rw [zpow_add₀ h2_ne, zpow_one]
      rw [h21, ← zpow_sub₀ h2_ne, ← zpow_natCast]
      congr 1; rw [hS_notT_card]
      have h1 : ((S_all.card - 1 : ℕ) : ℤ) = (S_all.card : ℤ) - 1 := Int.ofNat_sub hS_pos
      have h2 : ((S_all.card - T.card : ℕ) : ℤ) = (S_all.card : ℤ) - (T.card : ℤ) := Int.ofNat_sub hT_le_S
      rw [h1, h2]; ring
    have hsum_val : ∑ g ∈ G2, ((GluingSet11 (e (g * A₀)).1.out.2 (e (g * B₀)).1.out.2 n₁ n₂).ncard : ℂ) =
        (2 : ℂ) ^ ((S_all.card - 1 : ℕ) : ℤ) / (2 : ℂ) ^ (S_notT.card : ℤ) *
          ((Nat.card (𝓞 K)ˣ : ℂ) ^ 2 *
            (GrossGenus.idealClassCount C₁ n₁ : ℂ) * (GrossGenus.idealClassCount C₂ n₂ : ℂ)) := by
      have h2p_ne : (2 : ℂ) ^ (S_notT.card : ℤ) ≠ 0 := zpow_ne_zero _ h2_ne
      rw [div_mul_eq_mul_div, eq_div_iff h2p_ne, mul_comm]
      exact hc_eq
    rw [← Finset.mul_sum, hsum_val]
    have h1 : (2 / (Nat.card (𝓞 K)ˣ : ℂ) ^ 2) *
        ((2 : ℂ) ^ ((S_all.card - 1 : ℕ) : ℤ) / (2 : ℂ) ^ (S_notT.card : ℤ) *
          ((Nat.card (𝓞 K)ˣ : ℂ) ^ 2 * (GrossGenus.idealClassCount C₁ n₁ : ℂ) *
            (GrossGenus.idealClassCount C₂ n₂ : ℂ))) =
        ((2 : ℂ) * (2 : ℂ) ^ ((S_all.card - 1 : ℕ) : ℤ) / (2 : ℂ) ^ (S_notT.card : ℤ)) *
          ((GrossGenus.idealClassCount C₁ n₁ : ℂ) * (GrossGenus.idealClassCount C₂ n₂ : ℂ)) := by
      field_simp [hwK_ne]
    rw [h1, hpow_eq]
  · -- `¬ IsSquare (C₁ * C₂ * C_W)`: fiber `fib` is empty!
    rw [ite_eq_right hsq, mul_zero]
    have hempty : fib = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨A, B⟩ hmem
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hmem
      dsimp only at h1 h2
      refine hsq ⟨A, ?_⟩
      rw [← h1, ← h2, mul_assoc (B⁻¹ * A), mul_assoc (A * B), inv_mul_cancel, mul_one,
        mul_comm A B, ← mul_assoc (B⁻¹ * A), mul_comm B⁻¹ A, mul_assoc A B⁻¹ B, inv_mul_cancel, mul_one]
    simp [hempty]

set_option maxHeartbeats 800000 in
open Classical in
/-- **Gross (1987), Proposition 6.4 for `N = 11`** (internal version with `[Fact (¬ IsSquare (D : ℚ))]`). -/
private theorem coeff11_grossTheta11_eq_grossTraceRHS_aux {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) (m : ℕ) :
    TauTrack.GrossZagier.coeff11 m
        (TauTrack.GrossZagier.grossTheta11
          ((TauTrack.GrossZagier.emb1 D : ℚ) / 4)
          ((TauTrack.GrossZagier.emb2 D : ℚ) / 6)) =
      TauTrack.GrossZagier.GrossTraceLocal.grossTraceRHS 11 hD_fund m := by
  by_cases hm0 : m = 0
  · subst hm0
    exact coeff11_zero_grossTheta11_eq_grossTraceRHS hD_neg hD_fund hχ11
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let : Finite (X11Pos hD_neg hD_fund hχ11) := finite_X11Pos hD_neg hD_fund hχ11
  let : Fintype (X11Pos hD_neg hD_fund hχ11) := Fintype.ofFinite _
  rw [coeff11_eq_sum_X11Pos hD_neg hD_fund hχ11 m]
  rw [GrossTraceLocal.grossTraceRHS, ite_eq_right hm0]
  -- Replace `x.1.ord` with `x.1.out.1` and split each term via `bimod11_ncard_eq_boundary_add_interior`:
  have hord_eq : ∀ x : X11Pos hD_neg hD_fund hχ11, x.1.ord = x.1.out.1 := fun x ↦ by
    conv_lhs => rw [← Quotient.out_eq x.1]
    rfl
  have hterm_split : ∀ x₁ x₂ : X11Pos hD_neg hD_fund hχ11,
      ({b ∈ (bimod11 x₁.1.ord x₂.1.ord : Set B11) |
        nrd b = nrdScale11 x₁.1.ord x₂.1.ord * (m : ℚ)}.ncard : ℂ) =
      ({b ∈ (bimod11 x₁.1.out.1 x₂.1.out.1 : Set B11) |
        x₁.1.out.2.1 ⟨0, 1⟩ * b = b * x₂.1.out.2.1 ⟨0, 1⟩ ∧
        nrd b = nrdScale11 x₁.1.out.1 x₂.1.out.1 * (m : ℚ)}.ncard : ℂ) +
      ({b ∈ (bimod11 x₁.1.out.1 x₂.1.out.1 : Set B11) |
        x₁.1.out.2.1 ⟨0, 1⟩ * b = -b * x₂.1.out.2.1 ⟨0, 1⟩ ∧
        nrd b = nrdScale11 x₁.1.out.1 x₂.1.out.1 * (m : ℚ)}.ncard : ℂ) +
      ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ 11 ∣ m * D.natAbs - n₁),
        ((GluingSet11 x₁.1.out.2 x₂.1.out.2 n₁ ((m * D.natAbs - n₁) / 11)).ncard : ℂ) := by
    intro x₁ x₂
    rw [hord_eq x₁, hord_eq x₂]
    have hsplit := bimod11_ncard_eq_boundary_add_interior hD_neg hD_fund hχ11
      (by rw [Quotient.out_eq]; exact x₁.2) (by rw [Quotient.out_eq]; exact x₂.2) hm_pos
    exact_mod_cast hsplit
  simp_rw [hterm_split, Finset.sum_add_distrib, mul_add]
  rw [sum_boundary_n2_zero_11 hD_neg hD_fund hχ11 hm_pos,
    sum_boundary_n1_zero_11 hD_neg hD_fund hχ11 hm_pos]
  congr 1
  -- Interior sum: swap summation order and match `grossTraceInterior_11_eq_sum_classPairs`!
  have hswap : ∀ {α β : Type} (s₁ s₂ : Finset α) (t : Finset β) (f : α → α → β → ℂ),
      ∑ x₁ ∈ s₁, ∑ x₂ ∈ s₂, ∑ n₁ ∈ t, f x₁ x₂ n₁ =
      ∑ n₁ ∈ t, ∑ x₁ ∈ s₁, ∑ x₂ ∈ s₂, f x₁ x₂ n₁ := fun s₁ s₂ t f ↦ by
    calc ∑ x₁ ∈ s₁, ∑ x₂ ∈ s₂, ∑ n₁ ∈ t, f x₁ x₂ n₁
        = ∑ x₁ ∈ s₁, ∑ n₁ ∈ t, ∑ x₂ ∈ s₂, f x₁ x₂ n₁ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ n₁ ∈ t, ∑ x₁ ∈ s₁, ∑ x₂ ∈ s₂, f x₁ x₂ n₁ := Finset.sum_comm
  trans (2 / (Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ : ℂ) ^ 2) *
      ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ 11 ∣ m * D.natAbs - n₁),
        ∑ x₁ : X11Pos hD_neg hD_fund hχ11, ∑ x₂ : X11Pos hD_neg hD_fund hχ11,
          ((GluingSet11 x₁.1.out.2 x₂.1.out.2 n₁ ((m * D.natAbs - n₁) / 11)).ncard : ℂ)
  · congr 1
    refine (hswap _ _ _ _).trans ?_
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr (by ext x; simp) fun _ _ ↦
      Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
  rw [Finset.mul_sum, grossTraceInterior_11_eq_sum_classPairs hD_neg hD_fund hχ11 hm_pos]
  refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
  have h1 := interior_sum_11_eq_classPairs hD_neg hD_fund hχ11 hm_pos hn₁
  dsimp only at h1 ⊢
  exact h1

end OptimalEmbeddings11

/-- **Gross (1987), Proposition 6.4 for `N = 11`**: for every negative fundamental discriminant
`D < 0` with `χ_D(11) = -1` and every `m : ℕ`, the `q^m`-coefficient of the Gross height-pairing
modular form `grossTheta11` at `(emb1 D / 4, emb2 D / 6)` equals `grossTraceRHS 11 hD_fund m`. -/
theorem coeff11_grossTheta11_eq_grossTraceRHS {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχ11 : TauTrack.S75.TwistFricke.chiD hD_fund (11 : ZMod D.natAbs) = -1) (m : ℕ) :
    TauTrack.GrossZagier.coeff11 m
        (TauTrack.GrossZagier.grossTheta11
          ((TauTrack.GrossZagier.emb1 D : ℚ) / 4)
          ((TauTrack.GrossZagier.emb2 D : ℚ) / 6)) =
      TauTrack.GrossZagier.GrossTraceLocal.grossTraceRHS 11 hD_fund m := by
  have : Fact (¬ IsSquare (D : ℚ)) := ⟨fun ⟨r, hr⟩ ↦ by
    have h0 : (0 : ℚ) ≤ r * r := mul_self_nonneg r
    have hD_lt : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
    linarith⟩
  exact coeff11_grossTheta11_eq_grossTraceRHS_aux hD_neg hD_fund hχ11 m

end TauTrack.GrossZagier.GrossHeightPrime
