module

public import TauTrack.GrossZagier.Orders11
public import TauTrack.GrossZagier.Orders37
public import TauTrack.S75.TwistFricke
public import TauCeti.NumberTheory.QuadraticForm.Global.Quaternary
public import TauCeti.NumberTheory.QuadraticForm.Global.Ternary.Basic
public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
public import Mathlib.NumberTheory.Padics.Hensel
public import TauCeti.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol
import all Mathlib.Data.Nat.Prime.Defs
import all Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Aesop.Search.Queue
import TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Basic
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.Basic
import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.On
import TauCeti.Analysis.Contour.PwC1ImmersionOn
import TauCeti.Analysis.Contour.Winding.Number.Reverse
import TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import TauCeti.RepresentationTheory.Rep.ChangeOfGroup

/-!
# Hasse–Minkowski embeddings of `ℚ(√D)` into `B₁₁` and `B₃₇`

For any negative fundamental discriminant `D < 0` with `χ_D(N) = -1` (`N ∈ {11, 37}`), this module
constructs a pure imaginary element `δ` in the definite quaternion algebra `B_N` with reduced norm
`nrd δ = -D`, via local isotropy (Hensel's lemma at `2` and `N`, Hilbert symbols at primes
`ℓ ∉ {2, N}`, real isotropy from `D < 0`) and the Hasse–Minkowski theorem for quaternary
quadratic forms over `ℚ`.
-/

@[expose] public section

namespace TauTrack.GrossZagier.HasseMinkowskiQuat

open TauCeti IsDedekindDomain NumberField NumberField.InfinitePlace
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossZagier (B11 B37 nrd)
open scoped NumberField TensorProduct

attribute [local instance 10000] IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion

lemma isSquare_zmod_of_legendreSym_eq_one {p : ℕ} [Fact p.Prime] {a : ℤ}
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

lemma padic_exists_sq_add_const_eq_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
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

lemma padic2_exists_sq_add_const_eq_zero (c : ℤ) (hc : 8 ∣ 1 + c) :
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

lemma not_anisotropic_weightedSumSquares_rat_of_padic_zero {n : ℕ} (a : Fin n → ℚ)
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

lemma not_anisotropic_subform_three_of_hilbert {a : Fin 4 → ℚ}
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

lemma chiD_eval_eq_legendreSym {D : ℤ} [NeZero D.natAbs]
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

lemma rat_valuation_int_eq_one (ℓ : Nat.Primes) {n : ℤ} (hn0 : n ≠ 0)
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

end TauTrack.GrossZagier.HasseMinkowskiQuat
