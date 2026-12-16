/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.P67m131.DescentModel
import TauTrack.RankTwoTwist.L67.Local67

/-!
# The 2-descent for `E = 67a1 ⊗ χ₋₁₃₁`: the place 67

`W : Y² = f(X)` is the twist of the short model `Y² = X³ + 4X² − 192X − 1328` of `67a1` by
`d = −131` (`f(X) = d³ f₀(X/d)`), so the 67-adic root of `f` is `e = −131 e₀ ≡ 32 (mod 67)` with
`e₀ = 2θ_𝔮² − 6θ_𝔮 − 4` (`L67.eZ`), and the embedding `ev₆₇ : K → ℚ₆₇`, `T ↦ e`, sends `θ` to the
root `θ_𝔮 ≡ 37` of `L67.thetaQ`: it is the completion at `𝔮 = (θ² + θ + 1)`, the unramified
prime above 67 (`(67) = 𝔭² 𝔮`, `𝔭 = (θ² − θ − 7)`).

`E` has multiplicative reduction at 67; over `ℚ₆₇`, `f = (X − e) h` with `h ≡ (X − 45)² (mod 67)`.

* `even_valuation_sub_eW`: for every `(x, y) ∈ W(ℚ₆₇)` with `x ≠ e`, `v₆₇(x − e)` is even.
* `even_valuation_ev67_of_localCondition`: the `ev₆₇`-component of every class in the local
  image at 67 has even valuation (at `x = e` the Kummer image is `f'(e)`, a unit).
* `two_dvd_of_sixtyseven_mem_W`: with the norm, a unit of square norm satisfying the local
  condition at 67 has even valuation at both primes above 67
  (`ShaTwo19.additive_eq_of_two_primes`).

The arguments are those of `TwistFamily.ShaTwo19`, §§ 4–7, and of `RankTwoTwist/P19m83`.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.GenusOneBSD
open TauTrack.TwistFamily.ShaTwo19 (additive_eq_of_two_primes)
open TauTrack.RankTwoTwist.L67 (thetaQ thetaQ_eq toZMod_thetaQ coe_thetaQ_eq eZ eZ_eq
  toZMod_eZ coe_eZ coe_eZ_eq toZMod_eq_zero_iff_norm_lt_one toZMod_ne_zero_iff_norm_eq_one
  valuation_eq_of_norm_eq valuation_coe_eq_zero_of_toZMod_ne_zero norm_le_one_of_isIntegral
  valuation_Q_thetaQ valuation_P_thetaQ norm_int_P norm_int_Q natAbs_norm_P natAbs_norm_Q
  isMaximal_span_of_natAbs_norm eq_of_sixtyseven_mem P_notMem_Q Q_notMem_P
  not_dvd_norm_of_notMem_sixtyseven coe_P coe_Q norm_P norm_Q placeSixtySeven
  completionSixtySevenEquiv)
open scoped NumberField

namespace TauTrack.RankTwoTwist.P67m131.Descent

/-! ### 1. The 67-adic root `e = −131 e₀ ≡ 32` and the embedding `ev₆₇ : K → ℚ₆₇` -/

section SixtySeven

local instance factPrime67_1 : Fact (Nat.Prime 67) := ⟨by norm_num⟩

/-- The simple root `e = −131 e₀ ∈ ℤ₆₇` of `f`, `e ≡ 32 (mod 67)`. -/
noncomputable def eW : ℤ_[67] := -131 * eZ

theorem eW_eq : eW ^ 3 - 524 * eW ^ 2 - 3294912 * eW + 2985464848 = 0 := by
  unfold eW
  linear_combination (-2248091) * eZ_eq

theorem toZMod_eW : PadicInt.toZMod eW = 32 := by
  unfold eW
  simp only [map_mul, map_neg, map_ofNat, toZMod_eZ]
  decide

theorem coe_eW : (eW : ℚ_[67]) =
    -131 * (2 * (thetaQ : ℚ_[67]) ^ 2 - 6 * (thetaQ : ℚ_[67]) - 4) := by
  unfold eW
  rw [PadicInt.coe_mul, coe_eZ]
  rfl

theorem coe_eW_eq :
    (eW : ℚ_[67]) ^ 3 - 524 * (eW : ℚ_[67]) ^ 2 - 3294912 * (eW : ℚ_[67]) + 2985464848 = 0 := by
  have h := congrArg ((↑) : ℤ_[67] → ℚ_[67]) eW_eq
  push_cast at h
  exact h

/-- The embedding `ev₆₇ : K → ℚ₆₇`, `T ↦ e`, of the field factor (the place `𝔮` above 67). -/
noncomputable def ev67 (p : modelW.toAffine.f.Factors) : AdjoinRoot (p : ℚ[X]) →+* ℚ_[67] :=
  AdjoinRoot.lift (algebraMap ℚ ℚ_[67]) (eW : ℚ_[67]) (by
    rw [coe_factor_modelW p]
    simp only [eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C]
    simp only [map_neg, map_ofNat]
    linear_combination coe_eW_eq)

theorem ev67_root (p : modelW.toAffine.f.Factors) :
    ev67 p (AdjoinRoot.root (p : ℚ[X])) = (eW : ℚ_[67]) :=
  AdjoinRoot.lift_root _

/-- `ev₆₇ θ = θ_𝔮`: `e² + 786e − 2402540 − 68644 θ_𝔮 = (68644 θ_𝔮 − 343220) m(θ_𝔮)`. -/
theorem ev67_thetaW (p : modelW.toAffine.f.Factors) :
    ev67 p (thetaW p : AdjoinRoot (p : ℚ[X])) = (thetaQ : ℚ_[67]) := by
  rw [coe_thetaW, map_div₀, map_sub, map_add, map_mul, map_pow, ev67_root]
  simp only [map_ofNat]
  rw [div_eq_iff (by norm_num), coe_eW]
  linear_combination (68644 * (thetaQ : ℚ_[67]) - 343220) * coe_thetaQ_eq

theorem norm_ev67_le_one (p : modelW.toAffine.f.Factors) (a : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
    ‖ev67 p (a : AdjoinRoot (p : ℚ[X]))‖ ≤ 1 :=
  norm_le_one_of_isIntegral ((RingOfIntegers.isIntegral_coe a).map (ev67 p).toIntAlgHom)

/-- `ev₆₇` on the ring of integers, with values in `ℤ₆₇`. -/
noncomputable def evO67 (p : modelW.toAffine.f.Factors) :
    𝓞 (AdjoinRoot (p : ℚ[X])) →+* ℤ_[67] where
  toFun a := ⟨ev67 p (a : AdjoinRoot (p : ℚ[X])), norm_ev67_le_one p a⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp only [map_mul]; rfl
  map_zero' := by ext; simp
  map_add' a b := by ext; simp only [map_add]; rfl

theorem coe_evO67 (p : modelW.toAffine.f.Factors) (a : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
    (evO67 p a : ℚ_[67]) = ev67 p (a : AdjoinRoot (p : ℚ[X])) := rfl

/-- **Outside `𝔮 = (θ² + θ + 1)`, `ev₆₇` takes unit values.** -/
theorem valuation_ev67_eq_zero_of_notMem (p : modelW.toAffine.f.Factors)
    {a : 𝓞 (AdjoinRoot (p : ℚ[X]))} (ha : a ∉ Ideal.span {thetaW p ^ 2 + thetaW p + 1}) :
    Padic.valuation (ev67 p (a : AdjoinRoot (p : ℚ[X]))) = 0 := by
  have hθO : evO67 p (thetaW p) = thetaQ := Subtype.ext (ev67_thetaW p)
  obtain ⟨y, i, hi, hyi⟩ := (isMaximal_span_of_natAbs_norm (by norm_num)
    (natAbs_norm_Q (minpoly_thetaW p) (adjoin_thetaW p))).exists_inv ha
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hi
  have h := congrArg (fun z ↦ PadicInt.toZMod (evO67 p z)) hyi
  simp only [map_add, map_mul, map_pow, map_one, hθO, toZMod_thetaQ] at h
  have h0 : PadicInt.toZMod (evO67 p a) ≠ 0 := by
    intro h0
    rw [h0] at h
    revert h
    generalize PadicInt.toZMod (evO67 p y) = s
    generalize PadicInt.toZMod (evO67 p c) = t
    intro h
    have h43 : ((37 : ZMod 67) ^ 2 + 37 + 1) = 0 := by decide
    rw [h43, mul_zero, mul_zero, zero_add] at h
    exact zero_ne_one h
  rw [← coe_evO67]
  exact valuation_coe_eq_zero_of_toZMod_ne_zero h0

end SixtySeven

/-! ### 2. The parity at the primes above 67 -/

/-- **The parity at the primes above 67.** The primes of the factor ring above 67 are
`𝔭 = (θ² − θ − 7)` and `𝔮 = (θ² + θ + 1)`; the 67-adic valuation of the norm is `v_𝔭 + v_𝔮` and
that of `ev₆₇` is `v_𝔮`. So a unit of square norm whose image under `ev₆₇` has even valuation has even
valuation at both. -/
theorem two_dvd_of_sixtyseven_mem_W (p : modelW.toAffine.f.Factors)
    (w : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (h67w : (67 : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal)
    (u : (AdjoinRoot (p : ℚ[X]))ˣ) (hN : IsSquare (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X]))))
    (hE : Even (Padic.valuation (ev67 p (u : AdjoinRoot (p : ℚ[X]))))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  have hmin := minpoly_thetaW p
  have hgen := adjoin_thetaW p
  have hevθ := ev67_thetaW p
  set θ := thetaW p
  let e := factorEquivW p
  have he : ∀ b : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p,
      algebraMap (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X])) b =
        ((e b : 𝓞 (AdjoinRoot (p : ℚ[X]))) : AdjoinRoot (p : ℚ[X])) :=
    fun b ↦ (algebraMap_factorEquivW p b).symm
  have hmem : ∀ (π : 𝓞 (AdjoinRoot (p : ℚ[X])))
      (b : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p),
      b ∈ Ideal.span {e.symm π} ↔ e b ∈ Ideal.span {π} := by
    intro π b
    rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨e c, by rw [hc, map_mul, RingEquiv.apply_symm_apply]⟩
    · rintro ⟨c, hc⟩
      exact ⟨e.symm c, by rw [← e.symm_apply_apply b, hc, map_mul]⟩
  have hspan : ∀ π : 𝓞 (AdjoinRoot (p : ℚ[X])),
      (Ideal.span {π}).map e.symm = Ideal.span {e.symm π} := fun π ↦ by
    rw [Ideal.map_span, Set.image_singleton]
  have hN₁ := natAbs_norm_P hmin hgen
  have hN₂ := natAbs_norm_Q hmin hgen
  have hprime : ∀ π : 𝓞 (AdjoinRoot (p : ℚ[X])), (Algebra.norm ℤ π).natAbs = 67 →
      (Ideal.span {e.symm π} :
        Ideal (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)).IsPrime := by
    intro π hπ
    rw [← hspan]
    have := (isMaximal_span_of_natAbs_norm (by norm_num) hπ).isPrime
    exact Ideal.map_isPrime_of_equiv _
  have hbot : ∀ π : 𝓞 (AdjoinRoot (p : ℚ[X])), (Algebra.norm ℤ π).natAbs = 67 →
      (Ideal.span {e.symm π} : Ideal (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)) ≠ ⊥ := by
    intro π hπ
    rw [Ne, Ideal.span_singleton_eq_bot]
    intro h
    have h0 : π = 0 := by simpa using congrArg e h
    rw [h0, Algebra.norm_zero] at hπ
    exact absurd hπ (by norm_num)
  let w₁ : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :=
    ⟨Ideal.span {e.symm (θ ^ 2 - θ - 7)}, hprime _ hN₁, hbot _ hN₁⟩
  let w₂ : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :=
    ⟨Ideal.span {e.symm (θ ^ 2 + θ + 1)}, hprime _ hN₂, hbot _ hN₂⟩
  have h₂₁ : e.symm (θ ^ 2 + θ + 1) ∉ w₁.asIdeal := by
    change e.symm (θ ^ 2 + θ + 1) ∉ Ideal.span {e.symm (θ ^ 2 - θ - 7)}
    rw [hmem, RingEquiv.apply_symm_apply]
    exact Q_notMem_P hmin hgen
  have h₁₂ : e.symm (θ ^ 2 - θ - 7) ∉ w₂.asIdeal := by
    change e.symm (θ ^ 2 - θ - 7) ∉ Ideal.span {e.symm (θ ^ 2 + θ + 1)}
    rw [hmem, RingEquiv.apply_symm_apply]
    exact P_notMem_Q hmin hgen
  have hw : w = w₁ ∨ w = w₂ := by
    have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e
    have h67 : (67 : 𝓞 (AdjoinRoot (p : ℚ[X]))) ∈ w.asIdeal.map e := by
      have h := Ideal.mem_map_of_mem e h67w
      rwa [map_ofNat] at h
    rcases eq_of_sixtyseven_mem hmin hgen hP h67 with h | h
    · left
      ext1
      calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
        _ = Ideal.span {e.symm (θ ^ 2 - θ - 7)} := by rw [h, hspan]
    · right
      ext1
      calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
        _ = Ideal.span {e.symm (θ ^ 2 + θ + 1)} := by rw [h, hspan]
  have hval67 : padicValRat 67 (67 : ℚ) = 1 := by
    have h := padicValRat.self (p := 67) (by norm_num)
    simpa using h
  have hNorm := additive_eq_of_two_primes (L := AdjoinRoot (p : ℚ[X])) w₁ w₂ rfl rfl h₂₁ h₁₂
    (ν := fun x ↦ padicValRat 67 (Algebra.norm ℚ x)) (c₁ := 1) (c₂ := 1)
    (fun x y hx hy ↦ by
      simp only [map_mul]
      exact padicValRat.mul (Algebra.norm_ne_zero_iff.mpr hx) (Algebra.norm_ne_zero_iff.mpr hy))
    (by
      rw [he, RingEquiv.apply_symm_apply, coe_P, norm_P hmin hgen, padicValRat.neg, hval67])
    (by
      rw [he, RingEquiv.apply_symm_apply, coe_Q, norm_Q hmin hgen, hval67])
    (fun a ha₁ ha₂ ↦ by
      rw [he, ← Algebra.coe_norm_int, padicValRat.of_int, Nat.cast_eq_zero]
      exact padicValInt.eq_zero_of_not_dvd (not_dvd_norm_of_notMem_sixtyseven hmin hgen
        (fun h ↦ ha₁ ((hmem _ a).mpr h)) (fun h ↦ ha₂ ((hmem _ a).mpr h))))
    u
  have hEv := additive_eq_of_two_primes (L := AdjoinRoot (p : ℚ[X])) w₁ w₂ rfl rfl h₂₁ h₁₂
    (ν := fun x ↦ Padic.valuation (ev67 p x)) (c₁ := 0) (c₂ := 1)
    (fun x y hx hy ↦ by
      simp only [map_mul]
      exact Padic.valuation_mul ((map_ne_zero (ev67 p)).mpr hx) ((map_ne_zero (ev67 p)).mpr hy))
    (by
      rw [he, RingEquiv.apply_symm_apply, coe_P, map_sub, map_sub, map_pow, hevθ, map_ofNat]
      exact valuation_P_thetaQ)
    (by
      rw [he, RingEquiv.apply_symm_apply, coe_Q, map_add, map_add, map_pow, hevθ, map_one]
      exact valuation_Q_thetaQ)
    (fun a _ ha₂ ↦ by
      rw [he]
      exact valuation_ev67_eq_zero_of_notMem p (fun h ↦ ha₂ ((hmem _ a).mpr h)))
    u
  have hNsq : Even (padicValRat 67 (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X])))) := by
    obtain ⟨q, hq⟩ := hN
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact (Algebra.norm_ne_zero_iff.mpr u.ne_zero) (by rw [hq, mul_zero])
    rw [hq, padicValRat.mul hq0 hq0]
    exact ⟨_, rfl⟩
  rw [hNorm] at hNsq
  rw [hEv] at hE
  obtain ⟨a, ha⟩ := hNsq
  obtain ⟨b, hb⟩ := hE
  rcases hw with rfl | rfl
  · exact ⟨b - a, by linarith⟩
  · exact ⟨-b, by linarith⟩

/-! ### 3. The local condition at `ℚ₆₇` -/

section Local67

attribute [local instance 10000] IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion
local instance factPrime67_2 : Fact (Nat.Prime 67) := ⟨by norm_num⟩

/-- **The local claim, on coordinates.** For `(x, y) ∈ W(ℚ₆₇)` with `x ≠ e`, the 67-adic
valuation of `x − e` is even. Write `f = (X − e) h` with `h ≡ (X − 45)² (mod 67)`. If `v(x) < 0`
then `v(y²) = 3 v(x)`, so `v(x)` is even and `v(x − e) = v(x)`; if `x` is integral and
`x ≢ e`, `x − e` is a unit; if `x ≡ e`, `h(x) ≡ f'(e) ≢ 0` is a unit and `v(x − e) = 2 v(y)`. -/
theorem even_valuation_sub_eW {x y : ℚ_[67]}
    (hxy : y ^ 2 = x ^ 3 - 524 * x ^ 2 - 3294912 * x + 2985464848) (hx : x ≠ (eW : ℚ_[67])) :
    Even (Padic.valuation (x - (eW : ℚ_[67]))) := by
  set e : ℚ_[67] := (eW : ℚ_[67]) with he_def
  have hfact : y ^ 2 = (x - e) * (x ^ 2 + (e - 524) * x + (e ^ 2 - 524 * e - 3294912)) := by
    rw [hxy]
    linear_combination coe_eW_eq
  have hxe0 : x - e ≠ 0 := sub_ne_zero.mpr hx
  have he2 : ‖e - 524‖ ≤ 1 := by
    have h := PadicInt.norm_le_one (eW - 524)
    rw [PadicInt.norm_def] at h
    convert h using 2
    simp only [PadicInt.coe_sub]
    rfl
  have hc : ‖e ^ 2 - 524 * e - 3294912‖ ≤ 1 := by
    have h := PadicInt.norm_le_one (eW ^ 2 - 524 * eW - 3294912)
    rw [PadicInt.norm_def] at h
    convert h using 2
    simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow]
    rfl
  by_cases hxn : ‖x‖ ≤ 1
  · let xZ : ℤ_[67] := ⟨x, hxn⟩
    have hxZ : (xZ : ℚ_[67]) = x := rfl
    by_cases hres : PadicInt.toZMod xZ = 32
    · -- `x ≡ e`: `h(x)` is a unit
      set hZ : ℤ_[67] := xZ ^ 2 + (eW - 524) * xZ + (eW ^ 2 - 524 * eW - 3294912) with hhZ
      have hZres : PadicInt.toZMod hZ ≠ 0 := by
        rw [hhZ]
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hres, toZMod_eW]
        decide
      have hZv := valuation_coe_eq_zero_of_toZMod_ne_zero hZres
      have hZcoe : (hZ : ℚ_[67]) = x ^ 2 + (e - 524) * x + (e ^ 2 - 524 * e - 3294912) := by
        rw [hhZ]
        simp only [PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, hxZ]
        rfl
      have hZ0 : (hZ : ℚ_[67]) ≠ 0 := by
        have hn := (toZMod_ne_zero_iff_norm_eq_one hZ).mp hZres
        intro h0
        rw [PadicInt.norm_def, h0, norm_zero] at hn
        norm_num at hn
      rw [← hZcoe] at hfact
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [zero_pow two_ne_zero] at hfact
        exact mul_ne_zero hxe0 hZ0 hfact.symm
      have hv := congrArg Padic.valuation hfact
      rw [Padic.valuation_pow, Padic.valuation_mul hxe0 hZ0, hZv, add_zero] at hv
      exact ⟨Padic.valuation y, by rw [← hv]; push_cast; ring⟩
    · -- `x ≢ e`: `x − e` is a unit
      have hres' : PadicInt.toZMod (xZ - eW) ≠ 0 := by
        rw [map_sub, toZMod_eW, sub_ne_zero]
        exact hres
      have h := valuation_coe_eq_zero_of_toZMod_ne_zero hres'
      rw [PadicInt.coe_sub, hxZ] at h
      rw [h]
      exact ⟨0, by norm_num⟩
  · -- `v(x) < 0`
    have he1 : ‖e‖ ≤ 1 := PadicInt.norm_le_one eW
    have hx1 : 1 < ‖x‖ := not_le.mp hxn
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hx1
      norm_num at hx1
    have hn1 : ‖x - e‖ = ‖x‖ := by
      rw [sub_eq_add_neg, Padic.add_eq_max_of_ne (by rw [norm_neg]; linarith), norm_neg,
        max_eq_left (by linarith)]
    have hlin : ‖(e - 524) * x + (e ^ 2 - 524 * e - 3294912)‖ ≤ ‖x‖ := by
      refine (Padic.nonarchimedean _ _).trans (max_le ?_ (by linarith))
      rw [norm_mul]
      calc ‖e - 524‖ * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right he2 (norm_nonneg _)
        _ = ‖x‖ := one_mul _
    have hxx : ‖x‖ < ‖x ^ 2‖ := by
      rw [norm_pow]
      nlinarith
    have hn2 : ‖x ^ 2 + (e - 524) * x + (e ^ 2 - 524 * e - 3294912)‖ = ‖x‖ ^ 2 := by
      rw [add_assoc, Padic.add_eq_max_of_ne (by linarith), max_eq_left (by linarith), norm_pow]
    have hy : ‖y ^ 2‖ = ‖x ^ 3‖ := by
      rw [hfact, norm_mul, hn1, hn2, norm_pow]
      ring
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, norm_zero, norm_pow] at hy
      have : 0 < ‖x‖ ^ 3 := by positivity
      linarith
    have hv := valuation_eq_of_norm_eq (pow_ne_zero 2 hy0) (pow_ne_zero 3 hx0) hy
    rw [Padic.valuation_pow, Padic.valuation_pow] at hv
    have hv1 := valuation_eq_of_norm_eq hxe0 hx0 hn1
    rw [hv1]
    exact ⟨Padic.valuation y - Padic.valuation x, by push_cast at hv; linarith⟩

/-- Evaluation of `(W ⁄ ℚ₆₇).A` at `e`, composed with `completionSixtySevenEquiv`. -/
noncomputable def evEW :
    (modelW.baseChange (placeSixtySeven.adicCompletion ℚ)).toAffine.A →+* ℚ_[67] :=
  AdjoinRoot.lift completionSixtySevenEquiv.toRingHom (eW : ℚ_[67]) (by
    have hmap : (modelW.baseChange (placeSixtySeven.adicCompletion ℚ)).toAffine.f.map
        completionSixtySevenEquiv.toRingHom =
        (modelW.baseChange ℚ_[67]).toAffine.f := by
      rw [baseChange_f, baseChange_f, Polynomial.map_map]
      congr 1
      exact RingHom.ext_rat _ _
    rw [← Polynomial.eval_map, hmap, baseChange_f, f_modelW]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    simp only [map_neg, map_ofNat]
    linear_combination coe_eW_eq)

theorem evEW_comp_mapA (p : modelW.toAffine.f.Factors) :
    evEW.comp (modelW.toAffine.mapA (placeSixtySeven.adicCompletion ℚ)) =
      (ev67 p).comp (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
        modelW.toAffine.squarefree_f p).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · exact RingHom.ext_rat _ _
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have h1 : modelW.toAffine.mapA (placeSixtySeven.adicCompletion ℚ)
        (AdjoinRoot.root modelW.toAffine.f) =
        AdjoinRoot.root (modelW.baseChange (placeSixtySeven.adicCompletion ℚ)).toAffine.f := by
      rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]
    have h2 : AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f p
        (AdjoinRoot.root modelW.toAffine.f) = AdjoinRoot.root (p : ℚ[X]) := by
      rw [← AdjoinRoot.mk_X, AdjoinRoot.projFactor_mk, AdjoinRoot.mk_X]
    rw [h1, h2, evEW, AdjoinRoot.lift_root, ev67_root]

open scoped Classical in
/-- **The local claim at 67**: for every class in the local image at `ℚ₆₇`, the `ℚ₆₇`-component
`ev₆₇` of the Kummer image has even valuation (`c₆₇ = 1` is odd: the local image is
unramified). -/
theorem even_valuation_ev67_of_localCondition (p : modelW.toAffine.f.Factors)
    {u : modelW.toAffine.Aˣ}
    (hu : (QuotientGroup.mk u : modelW.toAffine.M) ∈
      modelW.toAffine.localCondition (placeSixtySeven.adicCompletion ℚ)) :
    Even (Padic.valuation (ev67 p (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
      modelW.toAffine.squarefree_f p (u : modelW.toAffine.A)))) := by
  let L := placeSixtySeven.adicCompletion ℚ
  let E := completionSixtySevenEquiv
  have hev : ev67 p (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
      modelW.toAffine.squarefree_f p (u : modelW.toAffine.A)) =
      evEW (modelW.toAffine.mapA L (u : modelW.toAffine.A)) :=
    (RingHom.congr_fun (evEW_comp_mapA p) (u : modelW.toAffine.A)).symm
  rw [hev]
  rw [mem_localCondition_iff, localRes_mk] at hu
  obtain ⟨P, hP⟩ := hu
  have hP' : (modelW.baseChange L).toAffine.μ₀ (Multiplicative.toAdd P) =
      (QuotientGroup.mk (Units.map (modelW.toAffine.mapA L).toMonoidHom u) :
        (modelW.baseChange L).toAffine.M) := by
    rw [← μ_apply]
    exact hP
  have even_of_eq : ∀ {a : (modelW.baseChange L).toAffine.Aˣ},
      (QuotientGroup.mk a : (modelW.baseChange L).toAffine.M) =
        (QuotientGroup.mk (Units.map (modelW.toAffine.mapA L).toMonoidHom u) :
          (modelW.baseChange L).toAffine.M) →
      Even (Padic.valuation (evEW (a : (modelW.baseChange L).toAffine.A))) →
      Even (Padic.valuation (evEW (modelW.toAffine.mapA L (u : modelW.toAffine.A)))) := by
    intro a ha hs
    obtain ⟨z, hz⟩ := QuotientGroup.eq.mp ha
    have hu_eq : Units.map (modelW.toAffine.mapA L).toMonoidHom u = a * z ^ 2 := by
      have hz' : z ^ 2 = a⁻¹ * Units.map (modelW.toAffine.mapA L).toMonoidHom u := hz
      rw [hz', mul_inv_cancel_left]
    have hv := congrArg (fun x : _ˣ => evEW (x : (modelW.baseChange L).toAffine.A)) hu_eq
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_mul,
      Units.val_pow_eq_pow_val, map_mul, map_pow] at hv
    have ha0 : evEW (a : (modelW.baseChange L).toAffine.A) ≠ 0 := (a.isUnit.map evEW).ne_zero
    have hz0 : evEW (z : (modelW.baseChange L).toAffine.A) ≠ 0 := (z.isUnit.map evEW).ne_zero
    rw [hv, Padic.valuation_mul ha0 (pow_ne_zero 2 hz0), Padic.valuation_pow]
    obtain ⟨k, hk⟩ := hs
    exact ⟨k + Padic.valuation (evEW (z : (modelW.baseChange L).toAffine.A)), by
      rw [hk]; push_cast; ring⟩
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · rw [hPt, ← Point.zero_def, μ₀_zero] at hP'
    refine even_of_eq hP' ⟨0, ?_⟩
    rw [Units.val_one, map_one, Padic.valuation_one]
    norm_num
  · rw [hPt, μ₀_some] at hP'
    set x' : ℚ_[67] := E x
    set y' : ℚ_[67] := E y
    have hevalf : E ((modelW.baseChange L).toAffine.f.eval x) =
        x' ^ 3 - 524 * x' ^ 2 - 3294912 * x' + 2985464848 := by
      rw [baseChange_f, f_modelW]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C, map_add, map_mul, map_pow]
      rw [E.commutes, E.commutes, E.commutes]
      simp only [map_neg, map_ofNat]
      ring
    have heq' : y' ^ 2 = x' ^ 3 - 524 * x' ^ 2 - 3294912 * x' + 2985464848 := by
      have heqL := (equation_iff_eval_f_eq_sq _ x y).mp hxy.1
      have h1 := congrArg E heqL
      rw [hevalf, map_pow] at h1
      exact h1.symm
    have hev_mk : ∀ q : L[X],
        evEW (AdjoinRoot.mk (modelW.baseChange L).toAffine.f q) =
          (q.map E.toRingHom).eval (eW : ℚ_[67]) := fun q => by
      rw [evEW, AdjoinRoot.lift_mk, Polynomial.eval_map]
    have hC : evEW (AdjoinRoot.mk (modelW.baseChange L).toAffine.f (C x)) = x' := by
      rw [hev_mk, Polynomial.map_C, Polynomial.eval_C]
      rfl
    have hX : evEW (AdjoinRoot.mk (modelW.baseChange L).toAffine.f X) = (eW : ℚ_[67]) := by
      rw [hev_mk, Polynomial.map_X, Polynomial.eval_X]
    by_cases hfx : (modelW.baseChange L).toAffine.f.eval x = 0
    · rw [μX_of_eval_f_eq_zero hfx] at hP'
      refine even_of_eq hP' ?_
      have hfx' : x' ^ 3 - 524 * x' ^ 2 - 3294912 * x' + 2985464848 = 0 := by
        rw [← hevalf, hfx, map_zero]
      have hfc : evEW (AdjoinRoot.mk (modelW.baseChange L).toAffine.f
            ((modelW.baseChange L).toAffine.fCofactor x)) =
          (eW : ℚ_[67]) ^ 2 + (x' + -524) * (eW : ℚ_[67]) + (x' ^ 2 + -524 * x' + -3294912) := by
        rw [hev_mk]
        simp only [Affine.fCofactor, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C,
          map_add, map_mul, map_pow]
        have ha2 : E.toRingHom (modelW.baseChange L).toAffine.a₂ = -524 := by
          change E (algebraMap ℚ L (-524)) = -524
          rw [E.commutes]
          norm_num
        have ha4 : E.toRingHom (modelW.baseChange L).toAffine.a₄ = -3294912 := by
          change E (algebraMap ℚ L (-3294912)) = -3294912
          rw [E.commutes]
          norm_num
        have hx : E.toRingHom x = x' := rfl
        rw [ha2, ha4, hx]
      rw [IsUnit.unit_spec, map_add, map_sub, map_add evEW, map_sub evEW, hC, hX, hfc]
      by_cases hxe : x' = (eW : ℚ_[67])
      · -- `x = e`: the value is `f'(e) ≡ 7 ≢ 0`
        rw [hxe]
        have hd : PadicInt.toZMod (3 * eW ^ 2 - 1048 * eW - 3294912) ≠ 0 := by
          simp only [map_sub, map_mul, map_pow, map_ofNat, toZMod_eW]
          decide
        have h := valuation_coe_eq_zero_of_toZMod_ne_zero hd
        have hcoe : ((3 * eW ^ 2 - 1048 * eW - 3294912 : ℤ_[67]) : ℚ_[67]) =
            3 * (eW : ℚ_[67]) ^ 2 - 1048 * (eW : ℚ_[67]) - 3294912 := by
          simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow]
          rfl
        rw [hcoe] at h
        rw [show (eW : ℚ_[67]) - (eW : ℚ_[67]) + ((eW : ℚ_[67]) ^ 2 +
            ((eW : ℚ_[67]) + -524) * (eW : ℚ_[67]) +
              ((eW : ℚ_[67]) ^ 2 + -524 * (eW : ℚ_[67]) + -3294912)) =
            3 * (eW : ℚ_[67]) ^ 2 - 1048 * (eW : ℚ_[67]) - 3294912 by ring, h]
        exact ⟨0, by norm_num⟩
      · -- another root: the cofactor vanishes and the value is `x − e`
        have hh : x' ^ 2 + ((eW : ℚ_[67]) - 524) * x' +
            ((eW : ℚ_[67]) ^ 2 - 524 * (eW : ℚ_[67]) - 3294912) = 0 := by
          have hprod : (x' - (eW : ℚ_[67])) * (x' ^ 2 + ((eW : ℚ_[67]) - 524) * x' +
              ((eW : ℚ_[67]) ^ 2 - 524 * (eW : ℚ_[67]) - 3294912)) = 0 := by
            linear_combination hfx' - coe_eW_eq
          exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hxe)
        have h := even_valuation_sub_eW heq' hxe
        convert h using 2
        linear_combination hh
    · rw [μX_of_eval_f_ne_zero hfx] at hP'
      refine even_of_eq hP' ?_
      rw [IsUnit.unit_spec, map_sub, map_sub evEW, hC, hX]
      have hxe : x' ≠ (eW : ℚ_[67]) := by
        intro h
        apply hfx
        apply E.injective
        rw [hevalf, map_zero, h]
        exact coe_eW_eq
      exact even_valuation_sub_eW heq' hxe

end Local67

end TauTrack.RankTwoTwist.P67m131.Descent
