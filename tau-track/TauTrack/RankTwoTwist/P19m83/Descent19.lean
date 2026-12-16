/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.P19m83.DescentModel

/-!
# The 2-descent for `E = 19a1 ⊗ χ₋₈₃`: the place 19

`W : Y² = f(X)` is the twist of `ShaTwo19.modelM19 : Y² = g(X)` by 166 (`f(X) = 166³ g(X/166)`), so
the 19-adic root of `f` is `e = 166 e_{M19} ≡ 4 (mod 19)`, and the embedding
`ev₁₉ : K → ℚ₁₉`, `T ↦ e`, sends `θ` to the root `θ_𝔮 ≡ 4` of `ShaTwo19.thetaQ`: it is the
completion at `𝔮 = (4θ + 3)`, the unramified prime above 19 (`(19) = 𝔭² 𝔮`, `𝔭 = (θ + 3)`).

`E` has non-split multiplicative reduction of type `I₃` at 19 (`a₁₉(19a1) = 1`,
`χ₋₈₃(19) = −1`); over `ℚ₁₉`, `f = (X − e) h` with `h ≡ (X − 12)² (mod 19)`.

* `even_valuation_sub_eW`: for every `(x, y) ∈ W(ℚ₁₉)` with `x ≠ e`, `v₁₉(x − e)` is even.
* `even_valuation_ev19_of_localCondition`: the `ev₁₉`-component of every class in the local
  image at 19 has even valuation (at `x = e` the Kummer image is `f'(e)`, a unit).
* `two_dvd_of_nineteen_mem_W`: with the norm, a unit of square norm satisfying the local condition
  at 19 has even valuation at both primes above 19 (`ShaTwo19.additive_eq_of_two_primes`).

The arguments are those of `TwistFamily.ShaTwo19`, §§ 4–7, with the root `e` rescaled.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.GenusOneBSD
open TauTrack.TwistFamily.ShaTwo19 (thetaQ thetaQ_eq toZMod_thetaQ coe_thetaQ_eq eZ eZ_eq
  toZMod_eZ coe_eZ coe_eZ_eq toZMod_eq_zero_iff_norm_lt_one toZMod_ne_zero_iff_norm_eq_one
  valuation_eq_of_norm_eq valuation_coe_eq_zero_of_toZMod_ne_zero norm_le_one_of_isIntegral
  valuation_four_mul_thetaQ_add_three valuation_thetaQ_add_three additive_eq_of_two_primes
  norm_int_generator_add_three norm_int_four_mul_generator_add_three isMaximal_span_of_norm_eq
  eq_of_nineteen_mem generator_add_three_notMem four_mul_generator_add_three_notMem
  not_dvd_norm_of_notMem_nineteen coe_add_three coe_four_mul_add_three norm_generator_add_three
  norm_four_mul_generator_add_three placeNineteen completionNineteenEquiv)
open scoped NumberField

namespace TauTrack.RankTwoTwist.P19m83.Descent

/-! ### 1. The 19-adic root `e = 166 e_{M19} ≡ 4` and the embedding `ev₁₉ : K → ℚ₁₉` -/

section Nineteen

local instance factPrime19_1 : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- The simple root `e = 166 e_{M19} ∈ ℤ₁₉` of `f`, `e ≡ 4 (mod 19)`. -/
noncomputable def eW : ℤ_[19] := 166 * eZ

theorem eW_eq : eW ^ 3 - 332 * eW ^ 2 - 992016 * eW + 539766928 = 0 := by
  unfold eW
  linear_combination 4574296 * eZ_eq

theorem toZMod_eW : PadicInt.toZMod eW = 4 := by
  unfold eW
  simp only [map_mul, map_ofNat, toZMod_eZ]
  decide

theorem coe_eW : (eW : ℚ_[19]) =
    166 * (-4 * (thetaQ : ℚ_[19]) ^ 2 - 5 * (thetaQ : ℚ_[19]) - 8) := by
  unfold eW
  rw [PadicInt.coe_mul, coe_eZ]
  rfl

theorem coe_eW_eq :
    (eW : ℚ_[19]) ^ 3 - 332 * (eW : ℚ_[19]) ^ 2 - 992016 * (eW : ℚ_[19]) + 539766928 = 0 := by
  have h := congrArg ((↑) : ℤ_[19] → ℚ_[19]) eW_eq
  push_cast at h
  exact h

/-- The embedding `ev₁₉ : K → ℚ₁₉`, `T ↦ e`, of the field factor (the place `𝔮` above 19). -/
noncomputable def ev19 (p : modelW.toAffine.f.Factors) : AdjoinRoot (p : ℚ[X]) →+* ℚ_[19] :=
  AdjoinRoot.lift (algebraMap ℚ ℚ_[19]) (eW : ℚ_[19]) (by
    rw [coe_factor_modelW p]
    simp only [eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C]
    simp only [map_neg, map_ofNat]
    linear_combination coe_eW_eq)

theorem ev19_root (p : modelW.toAffine.f.Factors) :
    ev19 p (AdjoinRoot.root (p : ℚ[X])) = (eW : ℚ_[19]) :=
  AdjoinRoot.lift_root _

/-- `ev₁₉ θ = θ_𝔮`: `2e² + 747e − 1653360 − 261782 θ_𝔮 = (881792 θ_𝔮 + 440896) g(θ_𝔮)`. -/
theorem ev19_thetaW (p : modelW.toAffine.f.Factors) :
    ev19 p (thetaW p : AdjoinRoot (p : ℚ[X])) = (thetaQ : ℚ_[19]) := by
  rw [coe_thetaW, map_div₀, map_sub, map_add, map_mul, map_mul, map_pow, ev19_root]
  simp only [map_ofNat]
  rw [div_eq_iff (by norm_num), coe_eW]
  linear_combination (881792 * (thetaQ : ℚ_[19]) + 440896) * coe_thetaQ_eq

theorem norm_ev19_le_one (p : modelW.toAffine.f.Factors) (a : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
    ‖ev19 p (a : AdjoinRoot (p : ℚ[X]))‖ ≤ 1 :=
  norm_le_one_of_isIntegral ((RingOfIntegers.isIntegral_coe a).map (ev19 p).toIntAlgHom)

/-- `ev₁₉` on the ring of integers, with values in `ℤ₁₉`. -/
noncomputable def evO19 (p : modelW.toAffine.f.Factors) :
    𝓞 (AdjoinRoot (p : ℚ[X])) →+* ℤ_[19] where
  toFun a := ⟨ev19 p (a : AdjoinRoot (p : ℚ[X])), norm_ev19_le_one p a⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp only [map_mul]; rfl
  map_zero' := by ext; simp
  map_add' a b := by ext; simp only [map_add]; rfl

theorem coe_evO19 (p : modelW.toAffine.f.Factors) (a : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
    (evO19 p a : ℚ_[19]) = ev19 p (a : AdjoinRoot (p : ℚ[X])) := rfl

/-- **Outside `𝔮 = (4θ + 3)`, `ev₁₉` takes unit values.** -/
theorem valuation_ev19_eq_zero_of_notMem (p : modelW.toAffine.f.Factors)
    {a : 𝓞 (AdjoinRoot (p : ℚ[X]))} (ha : a ∉ Ideal.span {4 * thetaW p + 3}) :
    Padic.valuation (ev19 p (a : AdjoinRoot (p : ℚ[X]))) = 0 := by
  have hθO : evO19 p (thetaW p) = thetaQ := Subtype.ext (ev19_thetaW p)
  obtain ⟨y, i, hi, hyi⟩ := (isMaximal_span_of_norm_eq
    (norm_int_four_mul_generator_add_three (minpoly_thetaW p) (adjoin_thetaW p))).exists_inv ha
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hi
  have h := congrArg (fun z ↦ PadicInt.toZMod (evO19 p z)) hyi
  simp only [map_add, map_mul, map_ofNat, map_one, hθO, toZMod_thetaQ] at h
  have h0 : PadicInt.toZMod (evO19 p a) ≠ 0 := by
    intro h0
    rw [h0] at h
    revert h
    generalize PadicInt.toZMod (evO19 p y) = s
    generalize PadicInt.toZMod (evO19 p c) = t
    intro h
    have h43 : (4 * 4 + 3 : ZMod 19) = 0 := by decide
    rw [h43, mul_zero, mul_zero, zero_add] at h
    exact zero_ne_one h
  rw [← coe_evO19]
  exact valuation_coe_eq_zero_of_toZMod_ne_zero h0

end Nineteen

/-! ### 2. The parity at the primes above 19 -/

/-- **The parity at the primes above 19.** The primes of the factor ring above 19 are
`𝔭 = (θ + 3)` and `𝔮 = (4θ + 3)`; the 19-adic valuation of the norm is `v_𝔭 + v_𝔮` and that of
`ev₁₉` is `v_𝔮`. So a unit of square norm whose image under `ev₁₉` has even valuation has even
valuation at both. -/
theorem two_dvd_of_nineteen_mem_W (p : modelW.toAffine.f.Factors)
    (w : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (h19w : (19 : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal)
    (u : (AdjoinRoot (p : ℚ[X]))ˣ) (hN : IsSquare (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X]))))
    (hE : Even (Padic.valuation (ev19 p (u : AdjoinRoot (p : ℚ[X]))))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have hmin := minpoly_thetaW p
  have hgen := adjoin_thetaW p
  have hevθ := ev19_thetaW p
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
  have hN₁ := norm_int_generator_add_three hmin hgen
  have hN₂ := norm_int_four_mul_generator_add_three hmin hgen
  have hprime : ∀ π : 𝓞 (AdjoinRoot (p : ℚ[X])), Algebra.norm ℤ π = 19 →
      (Ideal.span {e.symm π} :
        Ideal (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)).IsPrime := by
    intro π hπ
    rw [← hspan]
    have := (isMaximal_span_of_norm_eq hπ).isPrime
    exact Ideal.map_isPrime_of_equiv _
  have hbot : ∀ π : 𝓞 (AdjoinRoot (p : ℚ[X])), Algebra.norm ℤ π = 19 →
      (Ideal.span {e.symm π} : Ideal (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)) ≠ ⊥ := by
    intro π hπ
    rw [Ne, Ideal.span_singleton_eq_bot]
    intro h
    have h0 : π = 0 := by simpa using congrArg e h
    rw [h0, Algebra.norm_zero] at hπ
    exact absurd hπ (by norm_num)
  let w₁ : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :=
    ⟨Ideal.span {e.symm (θ + 3)}, hprime _ hN₁, hbot _ hN₁⟩
  let w₂ : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :=
    ⟨Ideal.span {e.symm (4 * θ + 3)}, hprime _ hN₂, hbot _ hN₂⟩
  have h₂₁ : e.symm (4 * θ + 3) ∉ w₁.asIdeal := by
    change e.symm (4 * θ + 3) ∉ Ideal.span {e.symm (θ + 3)}
    rw [hmem, RingEquiv.apply_symm_apply]
    exact four_mul_generator_add_three_notMem hmin hgen
  have h₁₂ : e.symm (θ + 3) ∉ w₂.asIdeal := by
    change e.symm (θ + 3) ∉ Ideal.span {e.symm (4 * θ + 3)}
    rw [hmem, RingEquiv.apply_symm_apply]
    exact generator_add_three_notMem hmin hgen
  have hw : w = w₁ ∨ w = w₂ := by
    have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e
    have h19 : (19 : 𝓞 (AdjoinRoot (p : ℚ[X]))) ∈ w.asIdeal.map e := by
      have h := Ideal.mem_map_of_mem e h19w
      rwa [map_ofNat] at h
    rcases eq_of_nineteen_mem hmin hgen hP h19 with h | h
    · left
      ext1
      calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
        _ = Ideal.span {e.symm (θ + 3)} := by rw [h, hspan]
    · right
      ext1
      calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
        _ = Ideal.span {e.symm (4 * θ + 3)} := by rw [h, hspan]
  have hval19 : padicValRat 19 (19 : ℚ) = 1 := by
    have h := padicValRat.self (p := 19) (by norm_num)
    simpa using h
  have hNorm := additive_eq_of_two_primes (L := AdjoinRoot (p : ℚ[X])) w₁ w₂ rfl rfl h₂₁ h₁₂
    (ν := fun x ↦ padicValRat 19 (Algebra.norm ℚ x)) (c₁ := 1) (c₂ := 1)
    (fun x y hx hy ↦ by
      simp only [map_mul]
      exact padicValRat.mul (Algebra.norm_ne_zero_iff.mpr hx) (Algebra.norm_ne_zero_iff.mpr hy))
    (by
      rw [he, RingEquiv.apply_symm_apply, coe_add_three, norm_generator_add_three hmin hgen,
        hval19])
    (by
      rw [he, RingEquiv.apply_symm_apply, coe_four_mul_add_three,
        norm_four_mul_generator_add_three hmin hgen, hval19])
    (fun a ha₁ ha₂ ↦ by
      rw [he, ← Algebra.coe_norm_int, padicValRat.of_int, Nat.cast_eq_zero]
      exact padicValInt.eq_zero_of_not_dvd (not_dvd_norm_of_notMem_nineteen hmin hgen
        (fun h ↦ ha₁ ((hmem _ a).mpr h)) (fun h ↦ ha₂ ((hmem _ a).mpr h))))
    u
  have hEv := additive_eq_of_two_primes (L := AdjoinRoot (p : ℚ[X])) w₁ w₂ rfl rfl h₂₁ h₁₂
    (ν := fun x ↦ Padic.valuation (ev19 p x)) (c₁ := 0) (c₂ := 1)
    (fun x y hx hy ↦ by
      simp only [map_mul]
      exact Padic.valuation_mul ((map_ne_zero (ev19 p)).mpr hx) ((map_ne_zero (ev19 p)).mpr hy))
    (by
      rw [he, RingEquiv.apply_symm_apply, coe_add_three, map_add, hevθ, map_ofNat]
      exact valuation_thetaQ_add_three)
    (by
      rw [he, RingEquiv.apply_symm_apply, coe_four_mul_add_three, map_add, map_mul, hevθ,
        map_ofNat, map_ofNat]
      exact valuation_four_mul_thetaQ_add_three)
    (fun a _ ha₂ ↦ by
      rw [he]
      exact valuation_ev19_eq_zero_of_notMem p (fun h ↦ ha₂ ((hmem _ a).mpr h)))
    u
  have hNsq : Even (padicValRat 19 (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X])))) := by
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

/-! ### 3. The local condition at `ℚ₁₉` -/

section Local19

attribute [local instance 10000] IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion
local instance factPrime19_2 : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- **The local claim, on coordinates.** For `(x, y) ∈ W(ℚ₁₉)` with `x ≠ e`, the 19-adic
valuation of `x − e` is even. Write `f = (X − e) h` with `h ≡ (X − 12)² (mod 19)`. If `v(x) < 0`
then `v(y²) = 3 v(x)`, so `v(x)` is even and `v(x − e) = v(x)`; if `x` is integral and
`x ≢ e`, `x − e` is a unit; if `x ≡ e`, `h(x) ≡ f'(e) ≢ 0` is a unit and `v(x − e) = 2 v(y)`. -/
theorem even_valuation_sub_eW {x y : ℚ_[19]}
    (hxy : y ^ 2 = x ^ 3 - 332 * x ^ 2 - 992016 * x + 539766928) (hx : x ≠ (eW : ℚ_[19])) :
    Even (Padic.valuation (x - (eW : ℚ_[19]))) := by
  set e : ℚ_[19] := (eW : ℚ_[19]) with he_def
  have hfact : y ^ 2 = (x - e) * (x ^ 2 + (e - 332) * x + (e ^ 2 - 332 * e - 992016)) := by
    rw [hxy]
    linear_combination coe_eW_eq
  have hxe0 : x - e ≠ 0 := sub_ne_zero.mpr hx
  have he2 : ‖e - 332‖ ≤ 1 := by
    have h := PadicInt.norm_le_one (eW - 332)
    rw [PadicInt.norm_def] at h
    convert h using 2
    simp only [PadicInt.coe_sub]
    rfl
  have hc : ‖e ^ 2 - 332 * e - 992016‖ ≤ 1 := by
    have h := PadicInt.norm_le_one (eW ^ 2 - 332 * eW - 992016)
    rw [PadicInt.norm_def] at h
    convert h using 2
    simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow]
    rfl
  by_cases hxn : ‖x‖ ≤ 1
  · let xZ : ℤ_[19] := ⟨x, hxn⟩
    have hxZ : (xZ : ℚ_[19]) = x := rfl
    by_cases hres : PadicInt.toZMod xZ = 4
    · -- `x ≡ e`: `h(x)` is a unit
      set hZ : ℤ_[19] := xZ ^ 2 + (eW - 332) * xZ + (eW ^ 2 - 332 * eW - 992016) with hhZ
      have hZres : PadicInt.toZMod hZ ≠ 0 := by
        rw [hhZ]
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hres, toZMod_eW]
        decide
      have hZv := valuation_coe_eq_zero_of_toZMod_ne_zero hZres
      have hZcoe : (hZ : ℚ_[19]) = x ^ 2 + (e - 332) * x + (e ^ 2 - 332 * e - 992016) := by
        rw [hhZ]
        simp only [PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, hxZ]
        rfl
      have hZ0 : (hZ : ℚ_[19]) ≠ 0 := by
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
    have hlin : ‖(e - 332) * x + (e ^ 2 - 332 * e - 992016)‖ ≤ ‖x‖ := by
      refine (Padic.nonarchimedean _ _).trans (max_le ?_ (by linarith))
      rw [norm_mul]
      calc ‖e - 332‖ * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right he2 (norm_nonneg _)
        _ = ‖x‖ := one_mul _
    have hxx : ‖x‖ < ‖x ^ 2‖ := by
      rw [norm_pow]
      nlinarith
    have hn2 : ‖x ^ 2 + (e - 332) * x + (e ^ 2 - 332 * e - 992016)‖ = ‖x‖ ^ 2 := by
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

/-- Evaluation of `(W ⁄ ℚ₁₉).A` at `e`, composed with `completionNineteenEquiv`. -/
noncomputable def evEW :
    (modelW.baseChange (placeNineteen.adicCompletion ℚ)).toAffine.A →+* ℚ_[19] :=
  AdjoinRoot.lift completionNineteenEquiv.toRingHom (eW : ℚ_[19]) (by
    have hmap : (modelW.baseChange (placeNineteen.adicCompletion ℚ)).toAffine.f.map
        completionNineteenEquiv.toRingHom =
        (modelW.baseChange ℚ_[19]).toAffine.f := by
      rw [baseChange_f, baseChange_f, Polynomial.map_map]
      congr 1
      exact RingHom.ext_rat _ _
    rw [← Polynomial.eval_map, hmap, baseChange_f, f_modelW]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    simp only [map_neg, map_ofNat]
    linear_combination coe_eW_eq)

theorem evEW_comp_mapA (p : modelW.toAffine.f.Factors) :
    evEW.comp (modelW.toAffine.mapA (placeNineteen.adicCompletion ℚ)) =
      (ev19 p).comp (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
        modelW.toAffine.squarefree_f p).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · exact RingHom.ext_rat _ _
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have h1 : modelW.toAffine.mapA (placeNineteen.adicCompletion ℚ)
        (AdjoinRoot.root modelW.toAffine.f) =
        AdjoinRoot.root (modelW.baseChange (placeNineteen.adicCompletion ℚ)).toAffine.f := by
      rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]
    have h2 : AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f p
        (AdjoinRoot.root modelW.toAffine.f) = AdjoinRoot.root (p : ℚ[X]) := by
      rw [← AdjoinRoot.mk_X, AdjoinRoot.projFactor_mk, AdjoinRoot.mk_X]
    rw [h1, h2, evEW, AdjoinRoot.lift_root, ev19_root]

open scoped Classical in
/-- **The local claim at 19**: for every class in the local image at `ℚ₁₉`, the `ℚ₁₉`-component
`ev₁₉` of the Kummer image has even valuation (`c₁₉ = 1` is odd: the local image is
unramified). -/
theorem even_valuation_ev19_of_localCondition (p : modelW.toAffine.f.Factors)
    {u : modelW.toAffine.Aˣ}
    (hu : (QuotientGroup.mk u : modelW.toAffine.M) ∈
      modelW.toAffine.localCondition (placeNineteen.adicCompletion ℚ)) :
    Even (Padic.valuation (ev19 p (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
      modelW.toAffine.squarefree_f p (u : modelW.toAffine.A)))) := by
  let L := placeNineteen.adicCompletion ℚ
  let E := completionNineteenEquiv
  have hev : ev19 p (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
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
    set x' : ℚ_[19] := E x
    set y' : ℚ_[19] := E y
    have hevalf : E ((modelW.baseChange L).toAffine.f.eval x) =
        x' ^ 3 - 332 * x' ^ 2 - 992016 * x' + 539766928 := by
      rw [baseChange_f, f_modelW]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C, map_add, map_mul, map_pow]
      rw [E.commutes, E.commutes, E.commutes]
      simp only [map_neg, map_ofNat]
      ring
    have heq' : y' ^ 2 = x' ^ 3 - 332 * x' ^ 2 - 992016 * x' + 539766928 := by
      have heqL := (equation_iff_eval_f_eq_sq _ x y).mp hxy.1
      have h1 := congrArg E heqL
      rw [hevalf, map_pow] at h1
      exact h1.symm
    have hev_mk : ∀ q : L[X],
        evEW (AdjoinRoot.mk (modelW.baseChange L).toAffine.f q) =
          (q.map E.toRingHom).eval (eW : ℚ_[19]) := fun q => by
      rw [evEW, AdjoinRoot.lift_mk, Polynomial.eval_map]
    have hC : evEW (AdjoinRoot.mk (modelW.baseChange L).toAffine.f (C x)) = x' := by
      rw [hev_mk, Polynomial.map_C, Polynomial.eval_C]
      rfl
    have hX : evEW (AdjoinRoot.mk (modelW.baseChange L).toAffine.f X) = (eW : ℚ_[19]) := by
      rw [hev_mk, Polynomial.map_X, Polynomial.eval_X]
    by_cases hfx : (modelW.baseChange L).toAffine.f.eval x = 0
    · rw [μX_of_eval_f_eq_zero hfx] at hP'
      refine even_of_eq hP' ?_
      have hfx' : x' ^ 3 - 332 * x' ^ 2 - 992016 * x' + 539766928 = 0 := by
        rw [← hevalf, hfx, map_zero]
      have hfc : evEW (AdjoinRoot.mk (modelW.baseChange L).toAffine.f
            ((modelW.baseChange L).toAffine.fCofactor x)) =
          (eW : ℚ_[19]) ^ 2 + (x' + -332) * (eW : ℚ_[19]) + (x' ^ 2 + -332 * x' + -992016) := by
        rw [hev_mk]
        simp only [Affine.fCofactor, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C,
          map_add, map_mul, map_pow]
        have ha2 : E.toRingHom (modelW.baseChange L).toAffine.a₂ = -332 := by
          change E (algebraMap ℚ L (-332)) = -332
          rw [E.commutes]
          norm_num
        have ha4 : E.toRingHom (modelW.baseChange L).toAffine.a₄ = -992016 := by
          change E (algebraMap ℚ L (-992016)) = -992016
          rw [E.commutes]
          norm_num
        have hx : E.toRingHom x = x' := rfl
        rw [ha2, ha4, hx]
      rw [IsUnit.unit_spec, map_add, map_sub, map_add evEW, map_sub evEW, hC, hX, hfc]
      by_cases hxe : x' = (eW : ℚ_[19])
      · -- `x = e`: the value is `f'(e) ≡ 7 ≢ 0`
        rw [hxe]
        have hd : PadicInt.toZMod (3 * eW ^ 2 - 664 * eW - 992016) ≠ 0 := by
          simp only [map_sub, map_mul, map_pow, map_ofNat, toZMod_eW]
          decide
        have h := valuation_coe_eq_zero_of_toZMod_ne_zero hd
        have hcoe : ((3 * eW ^ 2 - 664 * eW - 992016 : ℤ_[19]) : ℚ_[19]) =
            3 * (eW : ℚ_[19]) ^ 2 - 664 * (eW : ℚ_[19]) - 992016 := by
          simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow]
          rfl
        rw [hcoe] at h
        rw [show (eW : ℚ_[19]) - (eW : ℚ_[19]) + ((eW : ℚ_[19]) ^ 2 +
            ((eW : ℚ_[19]) + -332) * (eW : ℚ_[19]) +
              ((eW : ℚ_[19]) ^ 2 + -332 * (eW : ℚ_[19]) + -992016)) =
            3 * (eW : ℚ_[19]) ^ 2 - 664 * (eW : ℚ_[19]) - 992016 by ring, h]
        exact ⟨0, by norm_num⟩
      · -- another root: the cofactor vanishes and the value is `x − e`
        have hh : x' ^ 2 + ((eW : ℚ_[19]) - 332) * x' +
            ((eW : ℚ_[19]) ^ 2 - 332 * (eW : ℚ_[19]) - 992016) = 0 := by
          have hprod : (x' - (eW : ℚ_[19])) * (x' ^ 2 + ((eW : ℚ_[19]) - 332) * x' +
              ((eW : ℚ_[19]) ^ 2 - 332 * (eW : ℚ_[19]) - 992016)) = 0 := by
            linear_combination hfx' - coe_eW_eq
          exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hxe)
        have h := even_valuation_sub_eW heq' hxe
        convert h using 2
        linear_combination hh
    · rw [μX_of_eval_f_ne_zero hfx] at hP'
      refine even_of_eq hP' ?_
      rw [IsUnit.unit_spec, map_sub, map_sub evEW, hC, hX]
      have hxe : x' ≠ (eW : ℚ_[19]) := by
        intro h
        apply hfx
        apply E.injective
        rw [hevalf, map_zero, h]
        exact coe_eW_eq
      exact even_valuation_sub_eW heq' hxe

end Local19

end TauTrack.RankTwoTwist.P19m83.Descent
