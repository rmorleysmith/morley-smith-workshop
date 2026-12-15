/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HeegnerDenom.Instance37b
import TauTrack.HeegnerDenom.HeegnerValues
import TauTrack.HeegnerBridge.BaseOne.HeckeOrbitOne
import TauTrack.Kolyvagin.Main
import TauCeti.NumberTheory.ClassNumberOne.HeegnerNumbers

/-!
# The CM base point of 37b1 over `Kneg7 = ℚ(√−7)`

Evaluates `denom37b` at the conductor-1 CM point `τ_Q = (−17 + √−7) / 74` (`Heegner.Level37.tauQ37`),
builds the split-prime data `H37Neg7 : HeegnerPrime Kneg7 37` (`37 = (5 − 4ω)(1 + 4ω)` with
`ω = (1 + √−7)/2`), and pins the exact `Kneg7`-rational Heegner point:

* `yK37b = ((−13 − ω)/4, (−17 + 3ω)/8) = ((−27 − √−7)/8, (−31 + 3√−7)/16) ∈ (E37bQ⁄Kneg7)(Kneg7)`.
* `x37b_tauQ37`: `A37b tauQ37 / d37b tauQ37 ^ 2 = (−27 − √−7) / 8`, proved from
  `Cert37b.apply_tauQ` + `Heegner.Level37.XY_tauQ37` + `etaSq_tauQ37` by continuity on `closure U37`
  (requiring no nonvanishing check on `FbF tauQ37`).
* `hconj_tauQ37`: `conjPointC E37bQ (bridge37b.param tauQ37) = −bridge37b.param tauQ37 + (8, 18)`,
  proved from `fricke 37 (γ_J • tauQ37) = J • tauQ37` with `γ_J = (4 1; −37 −9) ∈ Γ₀(37)`.
* `y37b_tauQ37`: `C37b tauQ37 / d37b tauQ37 ^ 3 = (−31 + 3√−7) / 16`, uniquely selected by
  `hconj_tauQ37` and the curve equation.
* `mapPointKToC_yK37b`: `mapPointKToC E37bQ Kneg7 ιKneg7_37 yK37b = bridge37b.param tauQ37`.
* `hlat_top_37`, `hlat_bot_37`: the conductor-1 lattice identifications for `H37Neg7` and `tauQ37`.
-/

open UpperHalfPlane hiding I
open Complex NumberField QuadraticAlgebra Matrix Matrix.SpecialLinearGroup WeierstrassCurve
open CongruenceSubgroup Filter Topology
open TauCeti TauCeti.ModularForm TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.Level11 (s7 s7_sq s7_im tau0 coe_tau0)
open TauTrack.Heegner.Level37 TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThirtySevenB
open TauTrack.BSDLadder.EichlerShimura37b TauTrack.Bridge37b
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.BaseOne TauTrack.Kolyvagin
open scoped MatrixGroups PeriodPair Real NumberField Polynomial

noncomputable section

namespace TauTrack.HeegnerDenom

attribute [local instance] TauTrack.Index11.fact_neg7
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg7 TauTrack.Kolyvagin.isTotallyComplex_Kneg7

/-! ## Arithmetic of `Kneg7 = ℚ(√−7)` and split prime `37` -/

theorem hdiscr_Kneg7 : NumberField.discr Kneg7 ≠ -4 ∧ NumberField.discr Kneg7 ≠ -3 := by
  rw [discr_Kneg7]; norm_num

theorem hCl_Kneg7 : Nat.card (Pic (intAddMulOrder Kneg7 1)) = 1 := by
  rw [card_pic_intAddMulOrder_one, Nat.card_eq_fintype_card]
  exact TauCeti.NumberField.classNumber_eq_one_of_mem_heegnerDiscriminants
    finrank_Kneg7 discr_Kneg7 (by simp)

/-- Complex embedding `Kneg7 →+* ℂ` sending `ω ↦ (1 + √−7) / 2` (so `2ω − 1 ↦ √−7`). -/
def ιKneg7_37 : Kneg7 →+* ℂ where
  toFun z := (z.re : ℂ) + (z.im : ℂ) * ((1 + s7) / 2)
  map_one' := by
    change ((1 : ℚ) : ℂ) + ((0 : ℚ) : ℂ) * ((1 + s7) / 2) = 1
    norm_num
  map_zero' := by simp
  map_mul' z w := by
    change ((z.re * w.re + (-2) * z.im * w.im : ℚ) : ℂ) +
        ((z.re * w.im + z.im * w.re + 1 * z.im * w.im : ℚ) : ℂ) * ((1 + s7) / 2) =
      ((z.re : ℂ) + (z.im : ℂ) * ((1 + s7) / 2)) * ((w.re : ℂ) + (w.im : ℂ) * ((1 + s7) / 2))
    push_cast
    linear_combination -(z.im : ℂ) * (w.im : ℂ) / 4 * s7_sq
  map_add' z w := by
    change ((z.re + w.re : ℚ) : ℂ) + ((z.im + w.im : ℚ) : ℂ) * ((1 + s7) / 2) = _
    push_cast; ring

theorem ιKneg7_37_mk (a b : ℚ) :
    ιKneg7_37 (⟨a, b⟩ : Kneg7) = (a : ℂ) + (b : ℂ) * ((1 + s7) / 2) := rfl

/-- Galois conjugation `a + bω ↦ (a + b) − bω` of `Kneg7 / ℚ`. -/
def galConjKneg7_37 : Kneg7 ≃ₐ[ℚ] Kneg7 where
  toFun z := ⟨z.re + z.im, -z.im⟩
  invFun z := ⟨z.re + z.im, -z.im⟩
  left_inv z := by ext <;> dsimp <;> ring
  right_inv z := by ext <;> dsimp <;> ring
  map_mul' z w := by
    ext
    · change (z.re * w.re + (-2) * z.im * w.im) + (z.re * w.im + z.im * w.re + 1 * z.im * w.im) =
        (z.re + z.im) * (w.re + w.im) + (-2) * (-z.im) * (-w.im)
      ring
    · change -(z.re * w.im + z.im * w.re + 1 * z.im * w.im) =
        (z.re + z.im) * (-w.im) + (-z.im) * (w.re + w.im) + 1 * (-z.im) * (-w.im)
      ring
  map_add' z w := by ext <;> dsimp <;> ring
  commutes' r := by ext <;> simp

theorem ιKneg7_37_galConj (z : Kneg7) :
    ιKneg7_37 (galConjKneg7_37 z) = starRingEnd ℂ (ιKneg7_37 z) := by
  have hs7_conj : starRingEnd ℂ s7 = -s7 := by simp [s7]
  simp only [ιKneg7_37, galConjKneg7_37, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    AlgEquiv.coe_mk, Equiv.coe_fn_mk, Rat.cast_add, Rat.cast_neg, map_add, map_mul, map_div₀,
    map_one, map_ofNat, map_ratCast, hs7_conj]
  ring

theorem isIntegral_omega_Kneg7_37 : _root_.IsIntegral ℤ (QuadraticAlgebra.omega : Kneg7) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C 2, ?_, ?_⟩
  · have h1 : (Polynomial.X - Polynomial.C 2 : ℤ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
    rw [Polynomial.Monic, show Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (2 : ℤ) =
      Polynomial.X ^ 2 + (-(Polynomial.X - Polynomial.C 2)) by ring]
    rw [Polynomial.leadingCoeff_add_of_degree_lt' (by
      rw [Polynomial.degree_neg, Polynomial.degree_X_pow]
      exact (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr h1)).trans_lt
        (by decide))]
    simp
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    have hω : (QuadraticAlgebra.omega : Kneg7) ^ 2 = QuadraticAlgebra.omega - 2 :=
      TauTrack.Index11.omega_sq_neg7
    change (QuadraticAlgebra.omega : Kneg7) ^ 2 - QuadraticAlgebra.omega + 2 = 0
    linear_combination hω

theorem isIntegral_mk_int_Kneg7_37 (m n : ℤ) :
    _root_.IsIntegral ℤ (⟨(m : ℚ), (n : ℚ)⟩ : Kneg7) := by
  have heq : (⟨(m : ℚ), (n : ℚ)⟩ : Kneg7) = (m : Kneg7) + (n : Kneg7) * QuadraticAlgebra.omega := by
    ext <;> simp
  rw [heq]
  exact _root_.IsIntegral.add (isIntegral_intCast m)
    (_root_.IsIntegral.mul (isIntegral_intCast n) isIntegral_omega_Kneg7_37)

theorem exists_int_coords_Kneg7_37 (z : 𝓞 Kneg7) :
    ∃ m n : ℤ, (z : Kneg7) = ⟨(m : ℚ), (n : ℚ)⟩ := by
  have hz : _root_.IsIntegral ℤ (z : Kneg7) := z.2
  have htr_int : _root_.IsIntegral ℤ ((z : Kneg7) + galConjKneg7_37 (z : Kneg7)) :=
    hz.add (hz.map (galConjKneg7_37.toAlgHom.restrictScalars ℤ))
  have hnm_int : _root_.IsIntegral ℤ ((z : Kneg7) * galConjKneg7_37 (z : Kneg7)) :=
    hz.mul (hz.map (galConjKneg7_37.toAlgHom.restrictScalars ℤ))
  have htr_eq : (z : Kneg7) + galConjKneg7_37 (z : Kneg7) =
      algebraMap ℚ Kneg7 (2 * (z : Kneg7).re + (z : Kneg7).im) := by
    ext
    · change (z : Kneg7).re + ((z : Kneg7).re + (z : Kneg7).im) =
        2 * (z : Kneg7).re + (z : Kneg7).im; ring
    · change (z : Kneg7).im + (-(z : Kneg7).im) = 0; ring
  have hnm_eq : (z : Kneg7) * galConjKneg7_37 (z : Kneg7) =
      algebraMap ℚ Kneg7 ((z : Kneg7).re ^ 2 + (z : Kneg7).re * (z : Kneg7).im +
        2 * (z : Kneg7).im ^ 2) := by
    ext
    · change (z : Kneg7).re * ((z : Kneg7).re + (z : Kneg7).im) +
        (-2) * (z : Kneg7).im * (-(z : Kneg7).im) =
        (z : Kneg7).re ^ 2 + (z : Kneg7).re * (z : Kneg7).im + 2 * (z : Kneg7).im ^ 2; ring
    · change (z : Kneg7).re * (-(z : Kneg7).im) +
        (z : Kneg7).im * ((z : Kneg7).re + (z : Kneg7).im) +
        1 * (z : Kneg7).im * (-(z : Kneg7).im) = 0; ring
  have htr_Q : _root_.IsIntegral ℤ (2 * (z : Kneg7).re + (z : Kneg7).im) :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := Kneg7)).mp (htr_eq ▸ htr_int)
  have hnm_Q : _root_.IsIntegral ℤ ((z : Kneg7).re ^ 2 + (z : Kneg7).re * (z : Kneg7).im +
      2 * (z : Kneg7).im ^ 2) :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := Kneg7)).mp (hnm_eq ▸ hnm_int)
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp htr_Q
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnm_Q
  have ha' : (a : ℚ) = 2 * (z : Kneg7).re + (z : Kneg7).im := ha
  have hb' : (b : ℚ) = (z : Kneg7).re ^ 2 + (z : Kneg7).re * (z : Kneg7).im +
      2 * (z : Kneg7).im ^ 2 := hb
  have h7s : 7 * (z : Kneg7).im ^ 2 = ((4 * b - a ^ 2 : ℤ) : ℚ) := by
    push_cast
    linear_combination 4 * hb'.symm - (a + (2 * (z : Kneg7).re + (z : Kneg7).im)) * ha'.symm
  let s : ℚ := (z : Kneg7).im
  have hs_den : s.den = 1 := by
    have hmul : (7 : ℤ) * s.num ^ 2 = (4 * b - a ^ 2) * (s.den : ℤ) ^ 2 := by
      have h1 : (7 : ℚ) * ((s.num : ℚ) / (s.den : ℚ)) ^ 2 = ((4 * b - a ^ 2 : ℤ) : ℚ) := by
        simpa [s, Rat.num_div_den] using h7s
      have hd0 : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_nz
      have h2 : (7 : ℚ) * (s.num : ℚ) ^ 2 = ((4 * b - a ^ 2 : ℤ) : ℚ) * (s.den : ℚ) ^ 2 := by
        field_simp at h1; linarith
      exact_mod_cast h2
    have hdvdZ : (s.den : ℤ) ^ 2 ∣ 7 * s.num ^ 2 := ⟨4 * b - a ^ 2, by linarith⟩
    have hdvdN : s.den ^ 2 ∣ 7 * s.num.natAbs ^ 2 := by
      have := Int.natAbs_dvd_natAbs.mpr hdvdZ
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hcop : Nat.Coprime (s.den ^ 2) (s.num.natAbs ^ 2) := s.reduced.symm.pow 2 2
    have hdvd7 : s.den ^ 2 ∣ 7 := hcop.dvd_of_dvd_mul_right hdvdN
    have hle7 : s.den ^ 2 ≤ 7 := Nat.le_of_dvd (by norm_num) hdvd7
    have hpos : 0 < s.den := s.den_pos
    have hlt3 : s.den < 3 := by nlinarith
    have : s.den = 1 ∨ s.den = 2 := by omega
    rcases this with h1 | h2
    · exact h1
    · rw [h2] at hdvd7; norm_num at hdvd7
  have hs_eq : (z : Kneg7).im = (s.num : ℚ) := by
    change s = (s.num : ℚ); rw [← Rat.num_div_den s, hs_den]; simp
  let n : ℤ := s.num
  have h4b : a ^ 2 + 7 * n ^ 2 = 4 * b := by
    have h1 : ((a ^ 2 + 7 * n ^ 2 : ℤ) : ℚ) = ((4 * b : ℤ) : ℚ) := by
      push_cast at h7s ⊢
      rw [hs_eq] at h7s
      change (a : ℚ) ^ 2 + 7 * (s.num : ℚ) ^ 2 = 4 * (b : ℚ)
      linarith
    exact_mod_cast h1
  have hpar : 2 ∣ (a - n) := by
    have hmod : (a * a + 7 * (n * n)) % 2 = 0 := by
      have hsq : a * a + 7 * (n * n) = 4 * b := by linarith
      omega
    have ha_sq := Int.mul_emod a a 2
    have hn_sq := Int.mul_emod n n 2
    rcases Int.emod_two_eq_zero_or_one a with ha2 | ha2 <;>
      rcases Int.emod_two_eq_zero_or_one n with hn2 | hn2
    · exact ⟨a / 2 - n / 2, by omega⟩
    · rw [ha2] at ha_sq; rw [hn2] at hn_sq; omega
    · rw [ha2] at ha_sq; rw [hn2] at hn_sq; omega
    · exact ⟨a / 2 - n / 2, by omega⟩
  obtain ⟨m, hm⟩ := hpar
  refine ⟨m, n, ?_⟩
  ext
  · change (z : Kneg7).re = (m : ℚ)
    have h1 : (2 : ℚ) * (z : Kneg7).re + (n : ℚ) = (a : ℚ) := by
      rw [← hs_eq]; exact ha'.symm
    have h2 : (a : ℚ) - (n : ℚ) = 2 * (m : ℚ) := by exact_mod_cast hm
    linarith
  · exact hs_eq

/-- `π₃₇ = 5 − 4ω ∈ 𝓞 Kneg7` (embedding to `3 − 2√−7`, norm `37`). -/
def pi37 : 𝓞 Kneg7 := ⟨⟨5, -4⟩, isIntegral_mk_int_Kneg7_37 5 (-4)⟩

/-- `π₃₇' = 1 + 4ω ∈ 𝓞 Kneg7` (embedding to `3 + 2√−7`, norm `37`). -/
def pi37' : 𝓞 Kneg7 := ⟨⟨1, 4⟩, isIntegral_mk_int_Kneg7_37 1 4⟩

theorem pi37_mul_pi37' : pi37 * pi37' = (37 : 𝓞 Kneg7) := by
  apply RingOfIntegers.ext
  change (⟨5, -4⟩ : Kneg7) * ⟨1, 4⟩ = (37 : Kneg7)
  have h37 : (37 : Kneg7) = ⟨37, 0⟩ := (map_ofNat (algebraMap ℚ Kneg7) 37).symm
  rw [h37]
  ext
  · change (5 : ℚ) * 1 + (-2) * (-4) * 4 = 37; norm_num
  · change (5 : ℚ) * 4 + (-4) * 1 + 1 * (-4) * 4 = 0; norm_num

theorem pi37_coprime_pi37' : Ideal.span {pi37} ⊔ Ideal.span {pi37'} = ⊤ := by
  rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
  refine ⟨(pi37' - 6) * pi37, Ideal.mul_mem_left _ _ (Ideal.subset_span rfl),
    (-6) * pi37', Ideal.mul_mem_left _ _ (Ideal.subset_span rfl), ?_⟩
  have hadd : pi37 + pi37' = 6 := by
    apply RingOfIntegers.ext
    change (⟨5, -4⟩ : Kneg7) + ⟨1, 4⟩ = (6 : Kneg7)
    have h6 : (6 : Kneg7) = ⟨6, 0⟩ := (map_ofNat (algebraMap ℚ Kneg7) 6).symm
    rw [h6]
    ext <;> norm_num
  have h1 : (pi37' - 6) * pi37 + (-6) * pi37' = pi37 * pi37' - 6 * (pi37 + pi37') := by ring
  rw [h1, hadd, pi37_mul_pi37']
  norm_num

private theorem absNorm_span_pi37_and_pi37' :
    Ideal.absNorm (Ideal.span {pi37}) = 37 ∧ Ideal.absNorm (Ideal.span {pi37'}) = 37 := by
  have hmul : Ideal.span {pi37} * Ideal.span {pi37'} = Ideal.span {(37 : 𝓞 Kneg7)} := by
    rw [Ideal.span_singleton_mul_span_singleton, pi37_mul_pi37']
  have hprod : Ideal.absNorm (Ideal.span {pi37}) * Ideal.absNorm (Ideal.span {pi37'}) = 37 ^ 2 := by
    rw [← map_mul, hmul, Ideal.absNorm_span_singleton]
    have hcast : (37 : 𝓞 Kneg7) = algebraMap ℤ (𝓞 Kneg7) (37 : ℤ) := by simp
    rw [hcast, Algebra.norm_algebraMap_of_basis (RingOfIntegers.basis Kneg7),
      ← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, finrank_Kneg7]
    norm_num
  have hne1 : Ideal.absNorm (Ideal.span {pi37}) ≠ 1 := by
    intro h1
    have htop := Ideal.absNorm_eq_one_iff.mp h1
    rw [Ideal.span_singleton_eq_top] at htop
    obtain ⟨u, hu⟩ := htop
    have hinv : ∃ c : 𝓞 Kneg7, pi37 * c = 1 := ⟨(u⁻¹ : (𝓞 Kneg7)ˣ), by rw [← hu, Units.mul_inv]⟩
    obtain ⟨c, hc⟩ := hinv
    have h37 : (37 : 𝓞 Kneg7) * c = pi37' := by
      rw [← pi37_mul_pi37', mul_comm pi37 pi37', mul_assoc, hc, mul_one]
    obtain ⟨m, n, hmn⟩ := exists_int_coords_Kneg7_37 c
    have hK := congrArg (algebraMap (𝓞 Kneg7) Kneg7) h37
    change (37 : Kneg7) * (c : Kneg7) = (⟨1, 4⟩ : Kneg7) at hK
    rw [hmn] at hK
    have hre := congrArg QuadraticAlgebra.re hK
    have h37K : (37 : Kneg7) = ⟨37, 0⟩ := (map_ofNat (algebraMap ℚ Kneg7) 37).symm
    rw [h37K] at hre
    change (37 : ℚ) * (m : ℚ) + (-2) * 0 * (n : ℚ) = 1 at hre
    have hZ : (37 : ℤ) * m = 1 := by exact_mod_cast (by linarith : (37 : ℚ) * (m : ℚ) = 1)
    omega
  have hne1' : Ideal.absNorm (Ideal.span {pi37'}) ≠ 1 := by
    intro h1
    have htop := Ideal.absNorm_eq_one_iff.mp h1
    rw [Ideal.span_singleton_eq_top] at htop
    obtain ⟨u, hu⟩ := htop
    obtain ⟨c, hc⟩ : ∃ c : 𝓞 Kneg7, pi37' * c = 1 := ⟨(u⁻¹ : (𝓞 Kneg7)ˣ), by rw [← hu, Units.mul_inv]⟩
    have h37 : (37 : 𝓞 Kneg7) * c = pi37 := by
      rw [← pi37_mul_pi37', mul_assoc, hc, mul_one]
    obtain ⟨m, n, hmn⟩ := exists_int_coords_Kneg7_37 c
    have hK := congrArg (algebraMap (𝓞 Kneg7) Kneg7) h37
    change (37 : Kneg7) * (c : Kneg7) = (⟨5, -4⟩ : Kneg7) at hK
    rw [hmn] at hK
    have hre := congrArg QuadraticAlgebra.re hK
    have h37K : (37 : Kneg7) = ⟨37, 0⟩ := (map_ofNat (algebraMap ℚ Kneg7) 37).symm
    rw [h37K] at hre
    change (37 : ℚ) * (m : ℚ) + (-2) * 0 * (n : ℚ) = 5 at hre
    have hZ : (37 : ℤ) * m = 5 := by exact_mod_cast (by linarith : (37 : ℚ) * (m : ℚ) = 5)
    omega
  have hp37 : Nat.Prime 37 := by norm_num
  have hdvd : Ideal.absNorm (Ideal.span {pi37}) ∣ 37 ^ 2 := ⟨_, hprod.symm⟩
  rw [Nat.dvd_prime_pow hp37] at hdvd
  obtain ⟨k, hk2, hk⟩ := hdvd
  have hk1 : k = 1 := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact absurd (by simpa using hk) hne1
    · rfl
    · rw [hk] at hprod
      have : Ideal.absNorm (Ideal.span {pi37'}) = 1 := by nlinarith
      exact absurd this hne1'
  subst hk1
  have ha : Ideal.absNorm (Ideal.span {pi37}) = 37 := by simpa using hk
  refine ⟨ha, ?_⟩
  rw [ha] at hprod
  nlinarith

/-- The split-prime data `H37Neg7 : HeegnerPrime Kneg7 37` with `𝔫 = (5 − 4ω)`, `𝔫' = (1 + 4ω)`. -/
def H37Neg7 : HeegnerPrime Kneg7 37 where
  𝔫 := Ideal.span {pi37}
  𝔫' := Ideal.span {pi37'}
  absNorm_𝔫 := absNorm_span_pi37_and_pi37'.1
  absNorm_𝔫' := absNorm_span_pi37_and_pi37'.2

theorem H37Neg7_mul : H37Neg7.𝔫 * H37Neg7.𝔫' = Ideal.span {(37 : 𝓞 Kneg7)} := by
  simp only [H37Neg7, Ideal.span_singleton_mul_span_singleton, pi37_mul_pi37']

theorem H37Neg7_ne : H37Neg7.𝔫 ≠ H37Neg7.𝔫' := by
  intro heq
  have h := pi37_coprime_pi37'
  change H37Neg7.𝔫 ⊔ H37Neg7.𝔫' = ⊤ at h
  rw [heq, sup_idem] at h
  have h1 := congrArg Ideal.absNorm h
  rw [H37Neg7.absNorm_𝔫', Ideal.absNorm_top] at h1
  norm_num at h1

theorem hlat_top_37 :
    ((scaleGL 37 • tauQ37).periodPair.lattice : Set ℂ) =
      ιKneg7_37 '' (Set.range (algebraMap (𝓞 Kneg7) Kneg7)) := by
  ext z; constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    refine ⟨(⟨((-9 * m + n : ℤ) : ℚ), (m : ℚ)⟩ : Kneg7),
      ⟨⟨⟨((-9 * m + n : ℤ) : ℚ), (m : ℚ)⟩, isIntegral_mk_int_Kneg7_37 _ _⟩, rfl⟩, ?_⟩
    simp only [ιKneg7_37, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tauQ37]
    push_cast; ring
  · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
    obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg7_37 y
    refine PeriodPair.mem_lattice.mpr ⟨b, a + 9 * b, ?_⟩
    change _ = ιKneg7_37 (y : Kneg7)
    rw [hab]
    simp only [ιKneg7_37, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tauQ37]
    push_cast; ring

theorem hlat_bot_37 :
    (((Units.mk0 (37 : ℂ) (by norm_num)) • tauQ37.periodPair).lattice : Set ℂ) =
      ιKneg7_37 '' (algebraMap (𝓞 Kneg7) Kneg7 '' (H37Neg7.𝔫' : Set (𝓞 Kneg7))) := by
  ext z; constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    let c : 𝓞 Kneg7 := ⟨⟨((5 * n - m : ℤ) : ℚ), ((m - 4 * n : ℤ) : ℚ)⟩,
      isIntegral_mk_int_Kneg7_37 _ _⟩
    refine ⟨(pi37' * c : 𝓞 Kneg7),
      ⟨pi37' * c, Ideal.mul_mem_right c _ (Ideal.subset_span rfl), rfl⟩, ?_⟩
    have hpc : ((pi37' * c : 𝓞 Kneg7) : Kneg7) =
        ⟨((37 * n - 9 * m : ℤ) : ℚ), (m : ℚ)⟩ := by
      change (⟨1, 4⟩ : Kneg7) * ⟨((5 * n - m : ℤ) : ℚ), ((m - 4 * n : ℤ) : ℚ)⟩ = _
      ext
      · change (1 : ℚ) * (5 * n - m : ℤ) + (-2) * 4 * (m - 4 * n : ℤ) = (37 * n - 9 * m : ℤ)
        push_cast; ring
      · change (1 : ℚ) * (m - 4 * n : ℤ) + 4 * (5 * n - m : ℤ) + 1 * 4 * (m - 4 * n : ℤ) = (m : ℤ)
        push_cast; ring
    change ιKneg7_37 ((pi37' * c : 𝓞 Kneg7) : Kneg7) = _
    rw [hpc]
    simp only [ιKneg7_37, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁,
      UpperHalfPlane.periodPair_ω₂, coe_tauQ37]
    push_cast; ring
  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy
    obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg7_37 c
    refine PeriodPair.mem_lattice.mpr ⟨4 * a + 5 * b, a + b, ?_⟩
    have hpc : ((pi37' * c : 𝓞 Kneg7) : Kneg7) =
        ⟨((a - 8 * b : ℤ) : ℚ), ((4 * a + 5 * b : ℤ) : ℚ)⟩ := by
      change (⟨1, 4⟩ : Kneg7) * (c : Kneg7) = _
      rw [hab]
      ext
      · change (1 : ℚ) * a + (-2) * 4 * b = (a - 8 * b : ℤ); push_cast; ring
      · change (1 : ℚ) * b + 4 * a + 1 * 4 * b = (4 * a + 5 * b : ℤ); push_cast; ring
    change _ = ιKneg7_37 ((pi37' * c : 𝓞 Kneg7) : Kneg7)
    rw [hpc]
    simp only [ιKneg7_37, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁,
      UpperHalfPlane.periodPair_ω₂, coe_tauQ37]
    push_cast; ring

/-! ## Exact evaluation of `denom37b` at `tauQ37` -/

theorem t37_tauQ37 : t37 tauQ37 = 3 - 2 * s7 := by
  rw [t37_eq_etaSq, etaSq_tauQ37]
  exact mul_div_cancel_right₀ _ (etaSq_scale_ne_zero tauQ37)

theorem d37b_tauQ37 : d37b tauQ37 = 4 - 2 * s7 := by
  rw [d37b, t37_tauQ37]; ring

theorem d37b_tauQ37_ne_zero : d37b tauQ37 ≠ 0 := by
  rw [d37b_tauQ37]
  intro h
  have := congrArg Complex.im h
  simp [s7_im] at this

theorem t37_fricke_tauQ37 : t37 (fricke 37 tauQ37) = 3 + 2 * s7 := by
  rw [t37_fricke, t37_tauQ37]
  have hne : (3 - 2 * s7 : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [s7_im] at this
  rw [div_eq_iff hne]
  linear_combination 4 * s7_sq

theorem d37b_fricke_tauQ37 : d37b (fricke 37 tauQ37) = 4 + 2 * s7 := by
  rw [d37b, t37_fricke_tauQ37]; ring

theorem d37b_fricke_tauQ37_ne_zero : d37b (fricke 37 tauQ37) ≠ 0 := by
  rw [d37b_fricke_tauQ37]
  intro h
  have := congrArg Complex.im h
  simp [s7_im] at this

/-- **`x_b(τ_Q) = (−27 − √−7) / 8`**, from `Cert37b.apply_tauQ` by continuity on `closure U37`. -/
theorem x37b_tauQ37 : A37b tauQ37 / d37b tauQ37 ^ 2 = (-27 - s7) / 8 := by
  let R : ℂ → ℂ := fun z ↦
    (A37b ∘ ofComplex) z * (phiF ∘ ofComplex) z ^ 2 *
        ((phiF ∘ ofComplex) z ^ 2 * (eta2F ∘ ofComplex) z +
          ((g4F ∘ ofComplex) z - 4 * (phiF ∘ ofComplex) z ^ 2) * (eta1F ∘ ofComplex) z +
          ((g4F ∘ ofComplex) z - 5 * (phiF ∘ ofComplex) z ^ 2) * (eta0F ∘ ofComplex) z) +
      (d37b ∘ ofComplex) z ^ 2 *
        (-((g4F ∘ ofComplex) z * (phiF ∘ ofComplex) z ^ 2 + 4 * (phiF ∘ ofComplex) z ^ 4) *
            (eta2F ∘ ofComplex) z +
          ((g4F ∘ ofComplex) z ^ 2 - 28 * (g4F ∘ ofComplex) z * (phiF ∘ ofComplex) z ^ 2 +
              33 * (phiF ∘ ofComplex) z ^ 4) * (eta1F ∘ ofComplex) z -
          (8 * (g4F ∘ ofComplex) z * (phiF ∘ ofComplex) z ^ 2 + 293 * (phiF ∘ ofComplex) z ^ 4) *
            (eta0F ∘ ofComplex) z)
  have hRU : ∀ z ∈ U37, R z = 0 := by
    intro z hz
    obtain ⟨hF, -, -⟩ := mem_U37 hz
    have h24 := apply_tauQ (ofComplex z)
    have hFA := FbF_mul_A37b (ofComplex z)
    have hmul : FbF (ofComplex z) * R z = 0 := by
      simp only [R, Function.comp_apply]
      linear_combination d37b (ofComplex z) ^ 2 * h24 +
        phiF (ofComplex z) ^ 2 *
          (phiF (ofComplex z) ^ 2 * eta2F (ofComplex z) +
            (g4F (ofComplex z) - 4 * phiF (ofComplex z) ^ 2) * eta1F (ofComplex z) +
            (g4F (ofComplex z) - 5 * phiF (ofComplex z) ^ 2) * eta0F (ofComplex z)) * hFA
    exact (mul_eq_zero.mp hmul).resolve_left hF
  have hR_cont : ContinuousAt R (tauQ37 : ℂ) := by
    have h1 : ContinuousAt (A37b ∘ ofComplex) (tauQ37 : ℂ) :=
      ((UpperHalfPlane.mdifferentiable_iff.mp mdiff_A37b).analyticOnNhd isOpen_upper _
        tauQ37.im_pos).continuousAt
    have h2 : ContinuousAt (d37b ∘ ofComplex) (tauQ37 : ℂ) :=
      ((UpperHalfPlane.mdifferentiable_iff.mp isGamma0Fn_d37b.mdiff).analyticOnNhd isOpen_upper _
        tauQ37.im_pos).continuousAt
    have h3 : ContinuousAt (phiF ∘ ofComplex) (tauQ37 : ℂ) :=
      (analyticOnNhd_comp phiF _ tauQ37.im_pos).continuousAt
    have h4 : ContinuousAt (g4F ∘ ofComplex) (tauQ37 : ℂ) :=
      (analyticOnNhd_comp g4F _ tauQ37.im_pos).continuousAt
    have h5 : ContinuousAt (eta0F ∘ ofComplex) (tauQ37 : ℂ) :=
      (analyticOnNhd_comp eta0F _ tauQ37.im_pos).continuousAt
    have h6 : ContinuousAt (eta1F ∘ ofComplex) (tauQ37 : ℂ) :=
      (analyticOnNhd_comp eta1F _ tauQ37.im_pos).continuousAt
    have h7 : ContinuousAt (eta2F ∘ ofComplex) (tauQ37 : ℂ) :=
      (analyticOnNhd_comp eta2F _ tauQ37.im_pos).continuousAt
    dsimp only [R]
    fun_prop
  have : (𝓝[U37] (tauQ37 : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_U37 tauQ37)
  have hR0 : R (tauQ37 : ℂ) = 0 :=
    tendsto_nhds_unique (hR_cont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ (hRU z hz).symm))
  simp only [R, Function.comp_apply, ofComplex_apply] at hR0
  have hg4_zero : g4F tauQ37 = 0 := by
    have hX := XY_tauQ37.1
    rw [X37, div_eq_zero_iff] at hX
    exact hX.resolve_right (pow_ne_zero 2 phiF_tauQ37_ne_zero)
  have heta2 : eta2F tauQ37 = t37 tauQ37 ^ 2 * eta0F tauQ37 := by
    rw [eta2F_apply, eta0F_apply, t37_eq_etaSq]
    have hb := etaSq_scale_ne_zero tauQ37
    field_simp [hb]
  have heta1 : eta1F tauQ37 = t37 tauQ37 * eta0F tauQ37 := by
    rw [eta1F_apply, eta0F_apply, t37_eq_etaSq]
    have hb := etaSq_scale_ne_zero tauQ37
    field_simp [hb]
  rw [hg4_zero, heta2, heta1, t37_tauQ37] at hR0
  have hfac : phiF tauQ37 ^ 4 * eta0F tauQ37 *
      (A37b tauQ37 * ((3 - 2 * s7) ^ 2 - 4 * (3 - 2 * s7) - 5) +
        d37b tauQ37 ^ 2 * (-4 * (3 - 2 * s7) ^ 2 + 33 * (3 - 2 * s7) - 293)) = 0 := by
    linear_combination hR0
  have hlin : A37b tauQ37 * ((3 - 2 * s7) ^ 2 - 4 * (3 - 2 * s7) - 5) +
      d37b tauQ37 ^ 2 * (-4 * (3 - 2 * s7) ^ 2 + 33 * (3 - 2 * s7) - 293) = 0 :=
    (mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (pow_ne_zero 4 phiF_tauQ37_ne_zero) (etaForm_ne_zero 0 12 rfl tauQ37))
  have hden_ne : (-36 - 4 * s7 : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [s7_im] at this
  have hsimp : (-36 - 4 * s7) * A37b tauQ37 + (-118 - 18 * s7) * d37b tauQ37 ^ 2 = 0 := by
    linear_combination hlin - 4 * A37b tauQ37 * s7_sq + 16 * d37b tauQ37 ^ 2 * s7_sq
  have hd2 : d37b tauQ37 ^ 2 ≠ 0 := pow_ne_zero 2 d37b_tauQ37_ne_zero
  rw [div_eq_div_iff hd2 (by norm_num : (8 : ℂ) ≠ 0)]
  have hkey : (-36 - 4 * s7) * (A37b tauQ37 * 8 - d37b tauQ37 ^ 2 * (-27 - s7)) = 0 := by
    linear_combination 8 * hsimp - 4 * d37b tauQ37 ^ 2 * s7_sq
  have hmul : A37b tauQ37 * 8 - d37b tauQ37 ^ 2 * (-27 - s7) = 0 :=
    (mul_eq_zero.mp hkey).resolve_left hden_ne
  linear_combination hmul

/-! ## Complex conjugation relation at `tauQ37` and exact `y_b(τ_Q)` -/

/-- `γ_J = (4 1; −37 −9) ∈ Γ₀(37)`, satisfying `w₃₇(γ_J • τ_Q) = J • τ_Q`. -/
def gammaJ37 : SL(2, ℤ) := ⟨!![4, 1; -37, -9], by norm_num [Matrix.det_fin_two_of]⟩

theorem gammaJ37_mem : gammaJ37 ∈ Gamma0 37 := by
  rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
  change (37 : ℤ) ∣ -37
  exact ⟨-1, by norm_num⟩

theorem fricke_gammaJ37_tauQ37 : fricke 37 (gammaJ37 • tauQ37) = UpperHalfPlane.J • tauQ37 := by
  apply UpperHalfPlane.ext
  rw [coe_fricke, coe_specialLinearGroup_apply, coe_J_smul, coe_tauQ37]
  simp only [gammaJ37, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast]
  push_cast
  have hs7_conj : starRingEnd ℂ s7 = -s7 := by simp [s7]
  simp only [map_div₀, map_add, map_neg, map_ofNat, hs7_conj]
  have h2 : (-37 : ℂ) * ((-17 + s7) / 74) + (-9 : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [s7_im] at this
  have h3 : (6 + 4 * s7 : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [s7_im] at this
  have h4 : (-1 - s7 : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [s7_im] at this
  have hgam : ((4 : ℂ) * ((-17 + s7) / 74) + 1) / ((-37 : ℂ) * ((-17 + s7) / 74) + -9) =
      (6 + 4 * s7) / (37 * (-1 - s7)) := by
    rw [div_eq_div_iff h2 (mul_ne_zero (by norm_num) h4)]
    ring
  rw [hgam]
  field_simp [h3, h4]
  linear_combination -4 * s7_sq

/-- **Conjugation relation at `tauQ37`**: `conj(param(τ_Q)) = −param(τ_Q) + (8, 18)`. -/
theorem hconj_tauQ37 :
    conjPointC E37bQ (bridge37b.param tauQ37) =
      (-1 : ℤ) • bridge37b.param tauQ37 + ratPointC E37bQ fricke37b.T₀ := by
  change conjPointC E37bQ (denom37b.base.param tauQ37) = _
  rw [← frickeBezout37b.param_J_smul tauQ37, ← fricke_gammaJ37_tauQ37]
  exact (fricke37b.param_fricke (gammaJ37 • tauQ37)).trans
    (by rw [bridge37b.param_smul gammaJ37 gammaJ37_mem tauQ37])

/-- **`y_b(τ_Q) = (−31 + 3√−7) / 16`**, uniquely pinned by the curve equation and `hconj_tauQ37`. -/
theorem y37b_tauQ37 : C37b tauQ37 / d37b tauQ37 ^ 3 = (-31 + 3 * s7) / 16 := by
  set x := A37b tauQ37 / d37b tauQ37 ^ 2
  set y := C37b tauQ37 / d37b tauQ37 ^ 3
  have hx : x = (-27 - s7) / 8 := x37b_tauQ37
  have heq := denom37b.equation_div d37b_tauQ37_ne_zero
  rw [Affine.equation_iff] at heq
  simp only [denom37b, E37bQ, curve37b1, WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃,
    map_a₄, map_a₆, eq_ratCast] at heq
  change y ^ 2 + 0 * x * y + 1 * y = x ^ 3 + 1 * x ^ 2 + (-23) * x + (-50) at heq
  rw [hx] at heq
  have hfac : (y - (-31 + 3 * s7) / 16) * (y - (15 - 3 * s7) / 16) = 0 := by
    linear_combination heq + ((-91 - s7) / 512 : ℂ) * s7_sq
  rcases mul_eq_zero.mp hfac with hy1 | hy2
  · exact sub_eq_zero.mp hy1
  · exfalso
    have hy : y = (15 - 3 * s7) / 16 := sub_eq_zero.mp hy2
    obtain ⟨h1, e1⟩ := param_eq_some_37b tauQ37 d37b_tauQ37_ne_zero
    have hconj := hconj_tauQ37
    rw [fricke37b_T₀_eq, neg_one_zsmul, e1, conjPointC_some] at hconj
    have hns8 : (E37bQ⁄ℂ).toAffine.Nonsingular (8 : ℂ) (18 : ℂ) := by
      rw [Affine.nonsingular_iff', Affine.equation_iff]
      simp [E37bQ, curve37b1, WeierstrassCurve.baseChange]
      norm_num
    have hP8 : ratPointC E37bQ P8 = Affine.Point.some (8 : ℂ) (18 : ℂ) hns8 :=
      (ratPointC_some nonsingular_eight_eighteen hns8 (by norm_num) (by norm_num)).symm
    rw [hP8] at hconj
    have hns_conj : (E37bQ⁄ℂ).toAffine.Nonsingular (starRingEnd ℂ x) (starRingEnd ℂ y) := by
      simpa using (E37bQ.toAffine.baseChange_nonsingular (f := (starRingEnd ℂ).toRatAlgHom)
        (RingHom.injective _) x y).mpr h1
    have hsum : Affine.Point.some x y h1 +
        Affine.Point.some (starRingEnd ℂ x) (starRingEnd ℂ y) hns_conj =
        Affine.Point.some (8 : ℂ) (18 : ℂ) hns8 := by
      rw [hconj, add_neg_cancel_left]
    have hs7_conj : starRingEnd ℂ s7 = -s7 := by simp [s7]
    have hx_conj : starRingEnd ℂ x = (-27 + s7) / 8 := by
      rw [hx]; simp only [map_div₀, map_sub, map_neg, map_ofNat, hs7_conj]; ring
    have hy_conj : starRingEnd ℂ y = (15 + 3 * s7) / 16 := by
      rw [hy]; simp only [map_div₀, map_sub, map_mul, map_ofNat, hs7_conj]; ring
    have hne : x ≠ starRingEnd ℂ x := by
      rw [hx_conj, hx]
      intro h
      have := congrArg Complex.im h
      simp [s7_im] at this
      have hpos : (0 : ℝ) < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    rw [Affine.Point.add_of_X_ne hne, Affine.Point.some.injEq] at hsum
    have hy18 := hsum.2
    obtain ⟨ha1, ha2, ha3, -, -⟩ := E37bC_coeffs
    simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.slope_of_X_ne hne, Affine.negY,
      ha1, ha2, ha3, zero_mul, sub_zero] at hy18
    rw [hx_conj, hy_conj, hx, hy] at hy18
    have hden : ((-27 - s7) / 8 - (-27 + s7) / 8 : ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp [s7_im] at this
      have hpos : (0 : ℝ) < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    have hslope : (((15 - 3 * s7) / 16 - (15 + 3 * s7) / 16) /
        ((-27 - s7) / 8 - (-27 + s7) / 8) : ℂ) = 3 / 2 := by
      rw [div_eq_iff hden]; ring
    rw [hslope] at hy18
    have hre := congrArg Complex.re hy18
    simp [s7] at hre
    norm_num at hre

/-! ## The explicit `Kneg7`-rational Heegner point `yK37b` -/

theorem nonsingular_yK37b :
    (E37bQ⁄Kneg7).toAffine.Nonsingular (⟨-13 / 4, -1 / 4⟩ : Kneg7) (⟨-17 / 8, 3 / 8⟩ : Kneg7) := by
  rw [Affine.nonsingular_iff', Affine.equation_iff]
  simp only [E37bQ, WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine]
  refine ⟨?_, ?_⟩
  · ext <;> simp [pow_succ] <;> norm_num
  · right
    intro h
    have him := congrArg QuadraticAlgebra.im h
    simp at him

/-- **The explicit CM Heegner point `yK37b = ((−13 − ω)/4, (−17 + 3ω)/8) ∈ (E37bQ⁄Kneg7)(Kneg7)`.** -/
def yK37b : (E37bQ⁄Kneg7).toAffine.Point :=
  .some (⟨-13 / 4, -1 / 4⟩ : Kneg7) (⟨-17 / 8, 3 / 8⟩ : Kneg7) nonsingular_yK37b

theorem mapPointKToC_yK37b :
    mapPointKToC E37bQ Kneg7 ιKneg7_37 yK37b = bridge37b.param tauQ37 := by
  obtain ⟨h1, e1⟩ := mapPointKToC_some E37bQ Kneg7 ιKneg7_37 nonsingular_yK37b
  obtain ⟨h2, e2⟩ := param_eq_some_37b tauQ37 d37b_tauQ37_ne_zero
  rw [yK37b, e1, e2, Affine.Point.some.injEq, x37b_tauQ37, y37b_tauQ37, ιKneg7_37_mk, ιKneg7_37_mk]
  constructor <;> push_cast <;> ring

/-- `t₀ = 5 − 4ω ∈ Kneg7` mapping to `t37 tauQ37 = 3 − 2√−7`. -/
def t0_37b : Kneg7 := ⟨5, -4⟩

theorem ιKneg7_37_t0 : ιKneg7_37 t0_37b = t37 tauQ37 := by
  rw [t0_37b, ιKneg7_37_mk, t37_tauQ37]
  push_cast; ring

end TauTrack.HeegnerDenom
