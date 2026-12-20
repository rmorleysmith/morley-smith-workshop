module

public import TauTrack.ShimuraKohnen.TwistAllD
public import TauTrack.S75.TwistFricke
public import TauTrack.ShimuraKohnen.ShimuraPlus
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.NumberTheory.BinaryQuadraticForm.Basic
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.NumberTheory.ModularForms.ModularSymbols.Basic
import all TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character
import all TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Character
import all TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Basic
import all TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Even
import all TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.BinaryForm
import all TauTrack.S54.Gauss32
import all TauTrack.ShimuraKohnen.GaussSign
import all TauTrack.ShimuraKohnen.ShimuraPlus
import all TauTrack.ShimuraKohnen.TwistAllD
import all TauTrack.ShimuraKohnen.TwistLocal
import all TauTrack.Siegel.MaassHecke
import all TauTrack.Siegel.PlusSpaceLevelFour
import TauCeti.Analysis.Complex.Fuchsian.TriangleOrder.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
import TauCeti.LinearAlgebra.RootSystem.DynkinType

/-!
# Shared Gauss-sum and `a = 0` Fourier evaluation for all fundamental `D < 0`

Builds the shared foundation needed by both Phase C (`LiftZeroAllD`, `LiftFourierAllD`,
`LiftCuspAllD`) and Phase D (`AdjointAllD`) of uniform Kohnen–Zagier (`docs/CS-KZ-GENERAL-D.md`):

* **2-adic and global `a = 0` evaluation** (`what2_zero`, `what_zero_allD`):
  for every fundamental discriminant `D < 0` and `μ ∈ {0, 1}`,
  `(kdD D hD hDneg).what μ 0 b n = [4|D| ∣ b² + |D|μ] · χ_D(n) · i√|D|`.
* **Exact Gauss sum of `χ_D` for every fundamental `D < 0`** (`gaussSum_chiD`):
  `gaussSum (chiD hD) ZMod.stdAddChar = i√|D|`, read off directly from `what_zero_allD` at
  `μ = 0, b = 0, n = 1`.
* **Kronecker symbol and `PlusFundamental` bridge** (`kronDisc_eq_fundamentalDiscriminantChar`,
  `plusFundamental_of_isFundamentalDiscr_neg`): matches `TauTrack.Siegel.kronDisc D p` to
  `fundamentalDiscriminantChar D hD` at every prime `p`.
* **Unified component index `muD D`** (`0` if `4 ∣ D`, `1` if `D % 4 = 1`) and split-form weight
  `kdD_W_splitTriangularForm`: `(kdD D hD hDneg).W (muD D) 0 |D| c = χ_D(c)`.

No named inputs.
-/

@[expose] public section

open Complex TauCeti TauCeti.Multiquadratic
open scoped Real ComplexConjugate

namespace TauTrack.ShimuraKohnen

open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Siegel (kronDisc)

/-! ## Product formula for `fundamentalDiscriminantChar` along `NegFundData` -/

theorem fundamentalDiscriminantChar_eq_prod_negFundData {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (d : NegFundData D) (n : ℤ) :
    fundamentalDiscriminantChar D hD n =
      (if d.D2 = 1 then 1 else primeDiscriminantCharFun d.D2 n) *
        ∏ p ∈ d.S, jacobiSym n p := by
  classical
  rw [fundamentalDiscriminantChar_apply_int hD d.hs d.hprod n, genusCharFun_def, d.hs_eq]
  have hdisj : Disjoint (if d.D2 = 1 then ∅ else {d.D2}) (d.S.image oddPrimeDiscriminant) := by
    by_cases h1 : d.D2 = 1
    · simp [h1]
    · simp only [h1, ↓reduceIte, Finset.disjoint_singleton_left, Finset.mem_image]
      rintro ⟨p, hp, hpeq⟩
      have hev : IsEvenPrimeDiscriminant d.D2 := by
        rcases d.hD2_cases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h h1
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      rw [← hpeq] at hev
      exact not_isEvenPrimeDiscriminant_oddPrimeDiscriminant
        ((d.hS p hp).1.odd_of_ne_two (d.hS p hp).2) hev
  rw [Finset.prod_union hdisj]
  congr 1
  · by_cases h1 : d.D2 = 1 <;> simp [h1]
  · rw [Finset.prod_image]
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      exact primeDiscriminantCharFun_oddPrimeDiscriminant
        ((d.hS p hp).1.odd_of_ne_two (d.hS p hp).2) n
    · intro p _ q _ h
      have := congrArg Int.natAbs h
      simpa only [oddPrimeDiscriminant_natAbs] using this

/-! ## Local `a = 0` evaluation at the 2-adic factor `D₂ ∈ {1, −4, 8, −8}` -/

private theorem sum_chiM4_eRat4 (r : ℤ) :
    ∑ c : ZMod 4, (primeDiscriminantCharFun (-4) c.val : ℂ) * eRat 4 (r * c.val) =
      (primeDiscriminantCharFun (-4) r : ℂ) * (2 * I) := by
  change ∑ c : Fin 4, (primeDiscriminantCharFun (-4) c.val : ℂ) * eRat 4 (r * c.val) = _
  rw [Fin.sum_univ_four]
  have hc0 : primeDiscriminantCharFun (-4) 0 = 0 := by decide
  have hc1 : primeDiscriminantCharFun (-4) 1 = 1 := by decide
  have hc2 : primeDiscriminantCharFun (-4) 2 = 0 := by decide
  have hc3 : primeDiscriminantCharFun (-4) 3 = -1 := by decide
  have hv0 : ((0 : Fin 4).val : ℤ) = 0 := rfl
  have hv1 : ((1 : Fin 4).val : ℤ) = 1 := rfl
  have hv2 : ((2 : Fin 4).val : ℤ) = 2 := rfl
  have hv3 : ((3 : Fin 4).val : ℤ) = 3 := rfl
  rw [hv0, hv1, hv2, hv3, hc0, hc1, hc2, hc3]
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul, neg_mul, zero_add,
    add_zero, mul_one]
  have h1 : eRat 4 r = eRat 4 (r % 4) := (eRat_emod (by norm_num) r).symm
  have h3 : eRat 4 (r * 3) = eRat 4 (((r % 4) * 3) % 4) := by
    rw [← eRat_emod (by norm_num) (r * 3)]
    exact eRat_congr (by norm_num) (by simp [Int.mul_emod])
  have hchi : primeDiscriminantCharFun (-4) r = primeDiscriminantCharFun (-4) (r % 4) := by
    rw [primeDiscriminantCharFun_neg_four, primeDiscriminantCharFun_neg_four]
    congr 1
    exact (ZMod.intCast_eq_intCast_iff _ _ 4).mpr (Int.mod_modEq r 4).symm
  rw [h1, h3, hchi]
  have he41 : eRat 4 1 = I := by
    rw [eRat_four_eq_z8, show (2 : ℤ) * 1 = 2 by norm_num,
      show eRat 8 2 = z8 ^ 2 by rw [z8, eRat_pow, one_mul]; rfl, z8_sq]
  have he42 : eRat 4 2 = -1 := by
    rw [show (2 : ℤ) = 1 + 1 by norm_num, eRat_add, he41, I_mul_I]
  have he43 : eRat 4 3 = -I := by
    rw [show (3 : ℤ) = 2 + 1 by norm_num, eRat_add, he42, he41]; ring
  have hnn : 0 ≤ r % 4 := Int.emod_nonneg r (by norm_num)
  have hlt : r % 4 < 4 := Int.emod_lt_of_pos r (by norm_num)
  generalize r % 4 = m at hnn hlt ⊢
  interval_cases m <;>
    simp only [hc0, hc1, hc2, hc3, Int.cast_zero, Int.cast_one, Int.cast_neg,
      show (0 : ℤ) * 3 % 4 = 0 by decide, show (1 : ℤ) * 3 % 4 = 3 by decide,
      show (2 : ℤ) * 3 % 4 = 2 by decide, show (3 : ℤ) * 3 % 4 = 1 by decide,
      eRat_zero, he41, he42, he43] <;> ring

private theorem z8_add_z8_cube : z8 + z8 ^ 3 = (Real.sqrt 2 : ℂ) * I := by
  have hz5 : z8 ^ 2 * (z8 - z8 ^ 3) = z8 ^ 3 + z8 := by
    linear_combination -z8 * z8_pow_four
  rw [z8_sq, z8_sub_z8_cube] at hz5
  linear_combination -hz5

private theorem eRat8_small :
    eRat 8 0 = 1 ∧ eRat 8 1 = z8 ∧ eRat 8 2 = z8 ^ 2 ∧ eRat 8 3 = z8 ^ 3 ∧
    eRat 8 4 = -1 ∧ eRat 8 5 = -z8 ∧ eRat 8 6 = -z8 ^ 2 ∧ eRat 8 7 = -z8 ^ 3 := by
  have he : ∀ k : ℕ, eRat 8 (k : ℤ) = z8 ^ k := fun k ↦ by rw [z8, eRat_pow, one_mul]
  refine ⟨eRat_zero 8, by simpa using he 1, he 2, he 3, ?_, ?_, ?_, ?_⟩
  · change eRat 8 ((4 : ℕ) : ℤ) = -1; rw [he 4, z8_pow_four]
  · change eRat 8 ((5 : ℕ) : ℤ) = -z8; rw [he 5]; linear_combination z8 * z8_pow_four
  · change eRat 8 ((6 : ℕ) : ℤ) = -z8 ^ 2; rw [he 6]; linear_combination z8 ^ 2 * z8_pow_four
  · change eRat 8 ((7 : ℕ) : ℤ) = -z8 ^ 3; rw [he 7]; linear_combination z8 ^ 3 * z8_pow_four

private theorem sum_chi8_eRat8 (r : ℤ) :
    ∑ c : ZMod 8, (primeDiscriminantCharFun 8 c.val : ℂ) * eRat 8 (r * c.val) =
      (primeDiscriminantCharFun 8 r : ℂ) * (Real.sqrt 8 : ℂ) := by
  change ∑ c : Fin 8, (primeDiscriminantCharFun 8 c.val : ℂ) * eRat 8 (r * c.val) = _
  rw [Fin.sum_univ_eight]
  have h0 : primeDiscriminantCharFun 8 0 = 0 := by decide
  have h1 : primeDiscriminantCharFun 8 1 = 1 := by decide
  have h2 : primeDiscriminantCharFun 8 2 = 0 := by decide
  have h3 : primeDiscriminantCharFun 8 3 = -1 := by decide
  have h4 : primeDiscriminantCharFun 8 4 = 0 := by decide
  have h5 : primeDiscriminantCharFun 8 5 = -1 := by decide
  have h6 : primeDiscriminantCharFun 8 6 = 0 := by decide
  have h7 : primeDiscriminantCharFun 8 7 = 1 := by decide
  have hv0 : ((0 : Fin 8).val : ℤ) = 0 := rfl
  have hv1 : ((1 : Fin 8).val : ℤ) = 1 := rfl
  have hv2 : ((2 : Fin 8).val : ℤ) = 2 := rfl
  have hv3 : ((3 : Fin 8).val : ℤ) = 3 := rfl
  have hv4 : ((4 : Fin 8).val : ℤ) = 4 := rfl
  have hv5 : ((5 : Fin 8).val : ℤ) = 5 := rfl
  have hv6 : ((6 : Fin 8).val : ℤ) = 6 := rfl
  have hv7 : ((7 : Fin 8).val : ℤ) = 7 := rfl
  rw [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul, neg_mul, zero_add,
    add_zero, mul_one]
  have hmod : ∀ k : ℤ, eRat 8 (r * k) = eRat 8 (((r % 8) * k) % 8) := fun k ↦
    eRat_congr (by norm_num) ((ZMod.intCast_eq_intCast_iff _ _ 8).mpr (by
      change (r * k) % 8 = (r % 8 * k % 8) % 8
      rw [Int.emod_emod, Int.mul_emod r k 8, Int.mul_emod (r % 8) k 8, Int.emod_emod]))
  have hchi : primeDiscriminantCharFun 8 r = primeDiscriminantCharFun 8 (r % 8) := by
    rw [primeDiscriminantCharFun_eight, primeDiscriminantCharFun_eight]
    congr 1
    exact (ZMod.intCast_eq_intCast_iff _ _ 8).mpr (Int.mod_modEq r 8).symm
  rw [← eRat_emod (by norm_num) r, hmod 3, hmod 5, hmod 7, hchi, sqrt_eight_eq_z8]
  obtain ⟨he0, he1, he2, he3, he4, he5, he6, he7⟩ := eRat8_small
  have hnn : 0 ≤ r % 8 := Int.emod_nonneg r (by norm_num)
  have hlt : r % 8 < 8 := Int.emod_lt_of_pos r (by norm_num)
  generalize r % 8 = m at hnn hlt ⊢
  interval_cases m <;>
    norm_num [h0, h1, h2, h3, h4, h5, h6, h7, he0, he1, he2, he3, he4, he5, he6, he7] <;>
    ring

private theorem sum_chiM8_eRat8 (r : ℤ) :
    ∑ c : ZMod 8, (primeDiscriminantCharFun (-8) c.val : ℂ) * eRat 8 (r * c.val) =
      (primeDiscriminantCharFun (-8) r : ℂ) * ((Real.sqrt 8 : ℂ) * I) := by
  change ∑ c : Fin 8, (primeDiscriminantCharFun (-8) c.val : ℂ) * eRat 8 (r * c.val) = _
  rw [Fin.sum_univ_eight]
  have h0 : primeDiscriminantCharFun (-8) 0 = 0 := by decide
  have h1 : primeDiscriminantCharFun (-8) 1 = 1 := by decide
  have h2 : primeDiscriminantCharFun (-8) 2 = 0 := by decide
  have h3 : primeDiscriminantCharFun (-8) 3 = 1 := by decide
  have h4 : primeDiscriminantCharFun (-8) 4 = 0 := by decide
  have h5 : primeDiscriminantCharFun (-8) 5 = -1 := by decide
  have h6 : primeDiscriminantCharFun (-8) 6 = 0 := by decide
  have h7 : primeDiscriminantCharFun (-8) 7 = -1 := by decide
  have hv0 : ((0 : Fin 8).val : ℤ) = 0 := rfl
  have hv1 : ((1 : Fin 8).val : ℤ) = 1 := rfl
  have hv2 : ((2 : Fin 8).val : ℤ) = 2 := rfl
  have hv3 : ((3 : Fin 8).val : ℤ) = 3 := rfl
  have hv4 : ((4 : Fin 8).val : ℤ) = 4 := rfl
  have hv5 : ((5 : Fin 8).val : ℤ) = 5 := rfl
  have hv6 : ((6 : Fin 8).val : ℤ) = 6 := rfl
  have hv7 : ((7 : Fin 8).val : ℤ) = 7 := rfl
  rw [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul, neg_mul, zero_add,
    add_zero, mul_one]
  have hmod : ∀ k : ℤ, eRat 8 (r * k) = eRat 8 (((r % 8) * k) % 8) := fun k ↦
    eRat_congr (by norm_num) ((ZMod.intCast_eq_intCast_iff _ _ 8).mpr (by
      change (r * k) % 8 = (r % 8 * k % 8) % 8
      rw [Int.emod_emod, Int.mul_emod r k 8, Int.mul_emod (r % 8) k 8, Int.emod_emod]))
  have hchi : primeDiscriminantCharFun (-8) r = primeDiscriminantCharFun (-8) (r % 8) := by
    rw [primeDiscriminantCharFun_neg_eight, primeDiscriminantCharFun_neg_eight]
    congr 1
    exact (ZMod.intCast_eq_intCast_iff _ _ 8).mpr (Int.mod_modEq r 8).symm
  have hs8I : (Real.sqrt 8 : ℂ) * I = 2 * (z8 + z8 ^ 3) := by
    have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq zero_le_two]
    rw [h8, ofReal_mul, ofReal_ofNat, mul_assoc, ← z8_add_z8_cube]
  rw [← eRat_emod (by norm_num) r, hmod 3, hmod 5, hmod 7, hchi, hs8I]
  obtain ⟨he0, he1, he2, he3, he4, he5, he6, he7⟩ := eRat8_small
  have hnn : 0 ≤ r % 8 := Int.emod_nonneg r (by norm_num)
  have hlt : r % 8 < 8 := Int.emod_lt_of_pos r (by norm_num)
  generalize r % 8 = m at hnn hlt ⊢
  interval_cases m <;>
    norm_num [h0, h1, h2, h3, h4, h5, h6, h7, he0, he1, he2, he3, he4, he5, he6, he7] <;>
    ring

/-- Exact `a = 0` evaluation of the 2-adic local transform `what2` across all four cases
`(D₂, v₂ mod 4) ∈ {(1, 3), (−4, 1), (8, 3), (−8, 1)}`. -/
theorem what2_zero {D2 v2 μ b n : ℤ}
    (hD2v : (D2 = 1 ∧ v2 % 4 = 3) ∨ (D2 = -4 ∧ v2 % 4 = 1) ∨
      (D2 = 8 ∧ v2 % 4 = 3) ∨ (D2 = -8 ∧ v2 % 4 = 1))
    [NeZero D2.natAbs] :
    what2 D2 v2 μ 0 b n =
      if ((4 * D2.natAbs : ℕ) : ℤ) ∣ b ^ 2 + (D2.natAbs : ℤ) * v2 * μ then
        ((if D2 = 1 then (1 : ℤ) else primeDiscriminantCharFun D2 n) : ℂ) *
          conj (evenSign D2 v2) * (Real.sqrt D2.natAbs : ℂ)
      else 0 := by
  have hfactor : ∀ (hD2ne : D2 ≠ 1),
      what2 D2 v2 μ 0 b n =
        if ((4 * D2.natAbs : ℕ) : ℤ) ∣ b ^ 2 + (D2.natAbs : ℤ) * v2 * μ then
          ∑ c : ZMod D2.natAbs,
            (primeDiscriminantCharFun D2 c.val : ℂ) * eRat D2.natAbs ((v2 * n) * c.val)
        else 0 := by
    intro hD2ne
    unfold what2
    by_cases hdvd : ((4 * D2.natAbs : ℕ) : ℤ) ∣ b ^ 2 + (D2.natAbs : ℤ) * v2 * μ
    · simp only [hdvd, ↓reduceIte]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [mul_zero, zero_mul, sub_zero, hdvd, ↓reduceIte, chiForm2, hD2ne, dvd_zero]
      congr 2; ring
    · simp only [hdvd, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp only [mul_zero, zero_mul, sub_zero, hdvd, ↓reduceIte]
  rcases hD2v with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩
  · unfold what2
    have huniv : (Finset.univ : Finset (ZMod (1 : ℤ).natAbs)) = {0} := by
      change (Finset.univ : Finset (ZMod 1)) = {0}; decide
    rw [huniv, Finset.sum_singleton]
    simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_mul, sub_zero, eRat_zero, mul_one,
      chiForm2, ↓reduceIte, Int.cast_one, Int.natAbs_one, Nat.cast_one, one_mul, evenSign,
      map_one, Real.sqrt_one, ofReal_one]
  · rw [hfactor (by norm_num)]
    by_cases hdvd : ((4 * (-4 : ℤ).natAbs : ℕ) : ℤ) ∣ b ^ 2 + ((-4 : ℤ).natAbs : ℤ) * v2 * μ
    · simp only [hdvd, show (-4 : ℤ) ≠ 1 by norm_num, ↓reduceIte]
      have hs4 : (Real.sqrt ((-4 : ℤ).natAbs : ℝ) : ℂ) = 2 := by
        rw [show ((-4 : ℤ).natAbs : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        norm_num
      have hchi : primeDiscriminantCharFun (-4) (v2 * n) = primeDiscriminantCharFun (-4) n := by
        rw [primeDiscriminantCharFun_neg_four, primeDiscriminantCharFun_neg_four, Int.cast_mul,
          map_mul]
        have hv1 : (v2 : ZMod 4) = 1 :=
          (ZMod.intCast_eq_intCast_iff v2 1 4).mpr (by change v2 % 4 = 1 % 4; omega)
        rw [hv1, map_one, one_mul]
      change ∑ c : ZMod 4, (primeDiscriminantCharFun (-4) c.val : ℂ) * eRat 4 ((v2 * n) * c.val) = _
      rw [sum_chiM4_eRat4, hchi, hs4]
      simp only [evenSign, show (-4 : ℤ) ≠ 1 by norm_num, ↓reduceIte, map_neg, conj_I, neg_neg]
      ring
    · simp only [hdvd, ↓reduceIte]
  · rw [hfactor (by norm_num)]
    by_cases hdvd : ((4 * (8 : ℤ).natAbs : ℕ) : ℤ) ∣ b ^ 2 + ((8 : ℤ).natAbs : ℤ) * v2 * μ
    · simp only [hdvd, show (8 : ℤ) ≠ 1 by norm_num, ↓reduceIte]
      have hchi : primeDiscriminantCharFun 8 (v2 * n) =
          primeDiscriminantCharFun 8 v2 * primeDiscriminantCharFun 8 n := by
        rw [primeDiscriminantCharFun_eight, primeDiscriminantCharFun_eight,
          primeDiscriminantCharFun_eight, Int.cast_mul, map_mul]
      change ∑ c : ZMod 8, (primeDiscriminantCharFun 8 c.val : ℂ) * eRat 8 ((v2 * n) * c.val) = _
      rw [sum_chi8_eRat8, hchi, Int.cast_mul]
      simp only [evenSign, show (8 : ℤ) ≠ 1 by norm_num, show (8 : ℤ) ≠ -4 by norm_num,
        ↓reduceIte, map_intCast]
      have h8 : ((8 : ℤ).natAbs : ℝ) = 8 := by norm_num
      rw [h8]
      ring
    · simp only [hdvd, ↓reduceIte]
  · rw [hfactor (by norm_num)]
    by_cases hdvd : ((4 * (-8 : ℤ).natAbs : ℕ) : ℤ) ∣ b ^ 2 + ((-8 : ℤ).natAbs : ℤ) * v2 * μ
    · simp only [hdvd, show (-8 : ℤ) ≠ 1 by norm_num, ↓reduceIte]
      have hchi : primeDiscriminantCharFun (-8) (v2 * n) =
          primeDiscriminantCharFun (-8) v2 * primeDiscriminantCharFun (-8) n := by
        rw [primeDiscriminantCharFun_neg_eight, primeDiscriminantCharFun_neg_eight,
          primeDiscriminantCharFun_neg_eight, Int.cast_mul, map_mul]
      change ∑ c : ZMod 8,
          (primeDiscriminantCharFun (-8) c.val : ℂ) * eRat 8 ((v2 * n) * c.val) = _
      rw [sum_chiM8_eRat8, hchi, Int.cast_mul]
      simp only [evenSign, show (-8 : ℤ) ≠ 1 by norm_num, show (-8 : ℤ) ≠ -4 by norm_num,
        show (-8 : ℤ) ≠ 8 by norm_num, ↓reduceIte, map_mul, map_intCast, map_neg, conj_I, neg_neg]
      have h8 : ((-8 : ℤ).natAbs : ℝ) = 8 := by norm_num
      rw [h8]
      ring
    · simp only [hdvd, ↓reduceIte]

/-! ## Global `a = 0` evaluation and exact Gauss sum of `χ_D` -/

private theorem prod_odd_quadGaussP_eq {D : ℤ} (d : NegFundData D) :
    ∏ p ∈ d.S, (jacobiSym (d.uP p) p : ℂ) *
        (if hp : p ≠ 0 then @quadGaussP p ⟨hp⟩ else 0) =
      (jacobiSym (d.t2 : ℤ) d.tOdd : ℂ) * conj (oddConjSign d.tOdd) *
        (Real.sqrt d.tOdd : ℂ) := by
  classical
  have hterm : ∀ p ∈ d.S,
      (jacobiSym (d.uP p) p : ℂ) * (if hp : p ≠ 0 then @quadGaussP p ⟨hp⟩ else 0) =
        (jacobiSym (d.t2 : ℤ) p : ℂ) *
          ((jacobiSym ((d.tOdd / p : ℕ) : ℤ) p : ℂ) *
            (conj (oddConjSign p) * (Real.sqrt p : ℂ))) := by
    intro p hp
    have hp_pr : p.Prime := (d.hS p hp).1
    have hp0 : p ≠ 0 := hp_pr.ne_zero
    have : Fact p.Prime := ⟨hp_pr⟩
    have : NeZero p := ⟨hp0⟩
    have hp_ne2 : p ≠ 2 := (d.hS p hp).2
    have hdite : (if hp : p ≠ 0 then @quadGaussP p ⟨hp⟩ else 0) = quadGaussP p := by
      split_ifs; rfl
    rw [hdite]
    have hq : quadGaussP p = conj (oddConjSign p) * (Real.sqrt p : ℂ) := by
      rw [quadGaussP_eq p hp_ne2, oddConjSign]
      by_cases h1 : p % 4 = 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          map_one]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          map_neg, conj_I, neg_neg]
    have hjac : jacobiSym (d.uP p) p =
        jacobiSym (d.t2 : ℤ) p * jacobiSym ((d.tOdd / p : ℕ) : ℤ) p := by
      have hcop : Nat.Coprime (d.t / p) p := (d.coprime_t_div_p hp).symm
      have hsq : jacobiSym ((d.t / p : ℕ) : ℤ) p * jacobiSym ((d.t / p : ℕ) : ℤ) p = 1 := by
        rw [← sq]; exact jacobiSym.sq_one hcop.gcd_eq_one
      have hmul : jacobiSym (d.uP p) p * jacobiSym ((d.t / p : ℕ) : ℤ) p = 1 := by
        rw [← jacobiSym.mul_left]
        have h1 : jacobiSym (d.uP p * ((d.t / p : ℕ) : ℤ)) p = jacobiSym 1 p := by
          refine jacobiSym_eq_of_zmod_eq ?_
          simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_one] using d.uP_mul_t_div hp
        rw [h1, jacobiSym.one_left]
      have hu_eq : jacobiSym (d.uP p) p = jacobiSym ((d.t / p : ℕ) : ℤ) p := by
        calc jacobiSym (d.uP p) p
            = jacobiSym (d.uP p) p * (jacobiSym ((d.t / p : ℕ) : ℤ) p *
                jacobiSym ((d.t / p : ℕ) : ℤ) p) := by rw [hsq, mul_one]
          _ = (jacobiSym (d.uP p) p * jacobiSym ((d.t / p : ℕ) : ℤ) p) *
                jacobiSym ((d.t / p : ℕ) : ℤ) p := by ring
          _ = jacobiSym ((d.t / p : ℕ) : ℤ) p := by rw [hmul, one_mul]
      rw [hu_eq, d.t_eq, Nat.mul_div_assoc d.t2 (Finset.dvd_prod_of_mem _ hp), Nat.cast_mul,
        jacobiSym.mul_left]
    rw [hq, hjac, Int.cast_mul]
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
  have hjac2 : ∏ p ∈ d.S, (jacobiSym (d.t2 : ℤ) p : ℂ) = (jacobiSym (d.t2 : ℤ) d.tOdd : ℂ) := by
    rw [← Int.cast_prod]
    congr 1
    have haux : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
        ∏ p ∈ T, jacobiSym (d.t2 : ℤ) p = jacobiSym (d.t2 : ℤ) (∏ p ∈ T, p) := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | insert p s hp ih =>
        have : NeZero p := ⟨(hT p (Finset.mem_insert_self p s)).ne_zero⟩
        have : NeZero (∏ q ∈ s, q) := ⟨Finset.prod_ne_zero_iff.mpr fun q hq ↦
          (hT q (Finset.mem_insert_of_mem hq)).ne_zero⟩
        rw [Finset.prod_insert hp, Finset.prod_insert hp, jacobiSym.mul_right,
          ih (fun q hq ↦ hT q (Finset.mem_insert_of_mem hq))]
    exact haux d.S (fun p hp ↦ (d.hS p hp).1)
  have hrec := congrArg conj (prod_odd_gauss_reciprocity d.S d.hS)
  simp only [map_prod, map_mul, map_intCast, Complex.conj_ofReal] at hrec
  rw [hjac2, mul_assoc]
  exact congrArg ((jacobiSym (d.t2 : ℤ) d.tOdd : ℂ) * ·) hrec

/-- **Global `a = 0` evaluation of `Ŵ_μ(0, b, n)` for every negative fundamental discriminant
`D < 0`**: `(kdD D hD hDneg).what μ 0 b n = [4|D| ∣ b² + |D|μ] · χ_D(n) · i√|D|`. -/
theorem what_zero_allD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {μ : ℤ} (hμ : μ = 0 ∨ μ = 1) (b n : ℤ) :
    (kdD D hD hDneg).what μ 0 b n =
      if ((4 * D.natAbs : ℕ) : ℤ) ∣ b ^ 2 + (D.natAbs : ℤ) * μ then
        (fundamentalDiscriminantChar D hD n : ℂ) * (((Real.sqrt D.natAbs : ℝ) : ℂ) * I)
      else 0 := by
  classical
  set d := negFundData hD hDneg
  change (d.toTwistDatum hDneg).what μ 0 b n = _
  rw [d.what_eq_prod hDneg hμ, what2_zero d.hD2_v2_cases]
  have hp_eval : ∀ p ∈ d.S,
      NegFundData.whatP' p (d.uP p) 0 b n =
        if (p : ℤ) ∣ b then
          (jacobiSym n p : ℂ) *
            ((jacobiSym (d.uP p) p : ℂ) * (if hp : p ≠ 0 then @quadGaussP p ⟨hp⟩ else 0))
        else 0 := by
    intro p hp
    have hp_pr : p.Prime := (d.hS p hp).1
    have hp0 : p ≠ 0 := hp_pr.ne_zero
    have : Fact p.Prime := ⟨hp_pr⟩
    have : NeZero p := ⟨hp0⟩
    rw [NegFundData.whatP'_eq, whatP_of_dvd_a p (d.hS p hp).2 (dvd_zero _)]
    split_ifs
    · simp only [jacobiSym.mul_left, Int.cast_mul]; ring
    · rfl
  rw [Finset.prod_congr rfl hp_eval]
  have hdvd_iff : (((4 * D.natAbs : ℕ) : ℤ) ∣ b ^ 2 + (D.natAbs : ℤ) * μ) ↔
      (((4 * d.t2 : ℕ) : ℤ) ∣ b ^ 2 + (d.t2 : ℤ) * d.v2 * μ) ∧
      ∀ p ∈ d.S, (p : ℤ) ∣ b := by
    have h0 := d.dvd_four_t_iff μ 0 b 0
    simp only [mul_zero, sub_zero] at h0
    refine h0.trans (and_congr Iff.rfl (forall₂_congr fun p hp ↦ ?_))
    exact ⟨fun h ↦ (Int.prime_iff_natAbs_prime.mpr (by simpa using (d.hS p hp).1)).dvd_of_dvd_pow h,
      fun h ↦ dvd_pow h two_ne_zero⟩
  by_cases hcond : ((4 * D.natAbs : ℕ) : ℤ) ∣ b ^ 2 + (D.natAbs : ℤ) * μ
  · obtain ⟨h2, hpS⟩ := hdvd_iff.mp hcond
    simp only [hcond, h2, ↓reduceIte]
    have hprod_eq : ∏ p ∈ d.S, (if (p : ℤ) ∣ b then
          (jacobiSym n p : ℂ) *
            ((jacobiSym (d.uP p) p : ℂ) * (if hp : p ≠ 0 then @quadGaussP p ⟨hp⟩ else 0))
        else 0) =
        (∏ p ∈ d.S, (jacobiSym n p : ℂ)) *
          ∏ p ∈ d.S, (jacobiSym (d.uP p) p : ℂ) *
            (if hp : p ≠ 0 then @quadGaussP p ⟨hp⟩ else 0) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p hp ↦ by simp [hpS p hp]
    rw [hprod_eq, prod_odd_quadGaussP_eq d]
    have hsign := congrArg conj (NegFundData.sign_cancel d.hS d.hD2_cases d.v2_mul_tOdd_four)
    simp only [map_mul, conj_I, map_intCast, map_one] at hsign
    have hsign' : conj (evenSign d.D2 d.v2) * (jacobiSym (d.t2 : ℤ) d.tOdd : ℂ) *
        conj (oddConjSign d.tOdd) = I := by
      linear_combination I * hsign +
        (conj (evenSign d.D2 d.v2) * (jacobiSym (d.t2 : ℤ) d.tOdd : ℂ) *
          conj (oddConjSign d.tOdd)) * I_sq
    have hsqrt : (Real.sqrt d.t2 : ℂ) * (Real.sqrt d.tOdd : ℂ) = (Real.sqrt D.natAbs : ℂ) := by
      rw [← ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul, ← d.t_eq]; rfl
    have hchi : (fundamentalDiscriminantChar D hD n : ℂ) =
        ((if d.D2 = 1 then (1 : ℤ) else primeDiscriminantCharFun d.D2 n) : ℂ) *
          ∏ p ∈ d.S, (jacobiSym n p : ℂ) := by
      rw [fundamentalDiscriminantChar_eq_prod_negFundData hD d n, Int.cast_mul, Int.cast_prod]
      by_cases h1 : d.D2 = 1 <;> simp [h1]
    rw [hchi]
    calc ((if d.D2 = 1 then (1 : ℤ) else primeDiscriminantCharFun d.D2 n) : ℂ) *
            conj (evenSign d.D2 d.v2) * (Real.sqrt d.t2 : ℂ) *
            ((∏ p ∈ d.S, (jacobiSym n p : ℂ)) *
              ((jacobiSym (d.t2 : ℤ) d.tOdd : ℂ) * conj (oddConjSign d.tOdd) *
                (Real.sqrt d.tOdd : ℂ)))
        = (((if d.D2 = 1 then (1 : ℤ) else primeDiscriminantCharFun d.D2 n) : ℂ) *
            ∏ p ∈ d.S, (jacobiSym n p : ℂ)) *
            (((Real.sqrt d.t2 : ℂ) * (Real.sqrt d.tOdd : ℂ)) *
              (conj (evenSign d.D2 d.v2) * (jacobiSym (d.t2 : ℤ) d.tOdd : ℂ) *
                conj (oddConjSign d.tOdd))) := by ring
      _ = _ := by rw [hsqrt, hsign']
  · simp only [hcond, ↓reduceIte]
    have hnot := hdvd_iff.not.mp hcond
    rw [not_and_or] at hnot
    rcases hnot with h2 | hp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, zero_mul]
    · push Not at hp
      obtain ⟨p, hpS, hpb⟩ := hp
      rw [Finset.prod_eq_zero hpS (by simp [hpb]), mul_zero]

/-- **Exact quadratic Gauss sum for every negative fundamental discriminant `D < 0`**:
`∑_{a mod |D|} χ_D(a) e(a / |D|) = i√|D|`. -/
theorem gaussSum_chiD {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) :
    _root_.gaussSum (chiD hD) (ZMod.stdAddChar : AddChar (ZMod D.natAbs) ℂ) =
      ((Real.sqrt D.natAbs : ℝ) : ℂ) * I := by
  set d := negFundData hD hDneg
  have h0 := what_zero_allD hD hDneg (Or.inl rfl) 0 1
  simp only [sq, mul_zero, add_zero, dvd_zero, ↓reduceIte, Int.cast_one, map_one, one_mul] at h0
  rw [← h0]
  change ∑ a : ZMod D.natAbs, chiD hD a * ZMod.stdAddChar a =
    ∑ r : Fin D.natAbs, ((d.wOfData 0 0 0 (r : ℕ) : ℤ) : ℂ) *
      cexp (2 * ↑π * I * ((r : ℕ) : ℂ) * (1 : ℤ) / (D.natAbs : ℂ))
  refine Finset.sum_bij (fun (a : ZMod D.natAbs) _ ↦ (⟨a.val, ZMod.val_lt a⟩ : Fin D.natAbs))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a₁ _ a₂ _ h ↦ by
      have hv : a₁.val = a₂.val := congrArg Fin.val h
      rw [← ZMod.natCast_zmod_val a₁, ← ZMod.natCast_zmod_val a₂, hv])
    (fun r _ ↦ ⟨(r.val : ZMod D.natAbs), Finset.mem_univ _, Fin.ext (by
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt r.isLt])⟩)
    (fun a _ ↦ ?_)
  have ha_eq : a = ((a.val : ℕ) : ZMod D.natAbs) := (ZMod.natCast_zmod_val a).symm
  have hchar : chiD hD a = ((d.wOfData 0 0 0 a.val : ℤ) : ℂ) := by
    conv_lhs => rw [ha_eq]
    have hw : d.wOfData 0 0 0 a.val = binaryFormGenusChar d.s ⟨0, 0, a.val⟩ := by
      unfold NegFundData.wOfData; simp
    rw [hw]
    have hbg : binaryFormGenusChar d.s ⟨0, 0, a.val⟩ =
        fundamentalDiscriminantChar D hD (a.val : ℤ) := by
      rw [d.binaryFormGenusChar_eq_prod_chiForm 0 0 a.val 0 (Or.inl rfl)
        (by show (0 : ℤ) ^ 2 - 4 * 0 * a.val = D * 0; ring),
        fundamentalDiscriminantChar_eq_prod_negFundData hD d (a.val : ℤ)]
      simp only [chiForm2, chiFormP, dvd_zero, ↓reduceIte]
    rw [hbg]
    simp only [chiD, fundamentalDiscriminantCharCast_apply, Int.cast_natCast]
  have hexp : (ZMod.stdAddChar : AddChar (ZMod D.natAbs) ℂ) a =
      cexp (2 * ↑π * I * ((a.val : ℕ) : ℂ) * (1 : ℤ) / (D.natAbs : ℂ)) := by
    conv_lhs => rw [ha_eq, ← Int.cast_natCast (R := ZMod D.natAbs) a.val]
    rw [ZMod.stdAddChar_coe (N := D.natAbs) (a.val : ℤ)]
    congr 1
    push_cast
    ring
  rw [hchar, hexp]

/-! ## Kronecker symbol, `PlusFundamental`, and split-form weight -/

theorem kronDisc_eq_fundamentalDiscriminantChar {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    {p : ℕ} (hp : p.Prime) :
    kronDisc D p = fundamentalDiscriminantChar D hD (p : ZMod D.natAbs) := by
  by_cases h2 : p = 2
  · subst h2
    simp only [kronDisc, ↓reduceIte, Nat.cast_ofNat, fundamentalDiscriminantChar_two hD,
      ZMod.χ₈_int_eq_if_mod_eight]
    have h4 := hD.emod_four_eq_zero_or_one
    have h8 : D % 8 = 0 ∨ D % 8 = 1 ∨ D % 8 = 4 ∨ D % 8 = 5 := by omega
    rcases h8 with h | h | h | h <;> simp [h, show D % 2 = (D % 8) % 2 by omega]
  · simp only [kronDisc, h2, ↓reduceIte]
    have h := fundamentalDiscriminantChar_natCast_eq_jacobiSym hD (hp.odd_of_ne_two h2)
    simpa only [Int.cast_natCast] using h.symm

theorem three_le_natAbs_of_neg {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) :
    3 ≤ D.natAbs := by
  have h4 := hD.emod_four_eq_zero_or_one
  omega

theorem plusFundamental_of_isFundamentalDiscr_neg {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDneg : D < 0) : PlusFundamental (D.natAbs : ℤ) := by
  set d := negFundData hD hDneg
  have hD_eq : (D.natAbs : ℤ) = -D := by
    have := Int.ofNat_natAbs_of_nonpos hDneg.le; omega
  have h4 := hD.emod_four_eq_zero_or_one
  refine ⟨by omega, by omega, fun p hp hp2 ↦ ?_⟩
  have hp2N : p ^ 2 ∣ d.t := by exact_mod_cast hp2
  have hp_eq : p = 2 := by
    by_contra hne2
    have hcop2 : Nat.Coprime (p ^ 2) d.t2 := by
      refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left 2
      intro hdiv
      rcases d.hD2_cases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        simp only [NegFundData.t2, h] at hdiv
      · exact hp.not_dvd_one hdiv
      · exact hne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (hp.dvd_of_dvd_pow (by simpa [sq] using hdiv : p ∣ 2 ^ 2)))
      · exact hne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (hp.dvd_of_dvd_pow (by norm_num; exact hdiv : p ∣ 2 ^ 3)))
      · exact hne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (hp.dvd_of_dvd_pow (by norm_num; exact hdiv : p ∣ 2 ^ 3)))
    have hp2Odd : p ^ 2 ∣ d.tOdd := hcop2.dvd_of_dvd_mul_left (d.t_eq ▸ hp2N)
    have hsqfree : Squarefree d.tOdd := by
      have haux : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime) → Squarefree (∏ q ∈ T, q) := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => simp
        | insert q s hq ih =>
          rw [Finset.prod_insert hq]
          have hqpr := hT q (Finset.mem_insert_self q s)
          have hcop : Nat.Coprime q (∏ r ∈ s, r) := Nat.Coprime.prod_right fun r hr ↦
            (Nat.coprime_primes hqpr (hT r (Finset.mem_insert_of_mem hr))).mpr
              (fun h ↦ hq (h ▸ hr))
          exact (Nat.squarefree_mul hcop).mpr
            ⟨hqpr.squarefree, ih (fun r hr ↦ hT r (Finset.mem_insert_of_mem hr))⟩
      exact haux d.S (fun q hq ↦ (d.hS q hq).1)
    exact hp.not_isUnit (hsqfree p (by simpa [sq] using hp2Odd))
  subst hp_eq
  refine ⟨rfl, ?_⟩
  rcases d.hD2_cases with ⟨h1, _⟩ | ⟨h4', hm1⟩ | ⟨h8, hm3⟩ | ⟨hm8, hm1⟩
  · exfalso
    have hodd : Odd d.t := by
      rw [d.t_eq, show d.t2 = 1 by simp [NegFundData.t2, h1], one_mul]; exact d.tOdd_odd
    have h2 : 2 ∣ d.t := dvd_trans (by norm_num : 2 ∣ 2 ^ 2) hp2N
    obtain ⟨k, hk⟩ := hodd; omega
  · left
    have hdiv : (D.natAbs : ℤ) / 4 = (d.tOdd : ℤ) := by
      have ht : D.natAbs = 4 * d.tOdd := by simpa [NegFundData.t, NegFundData.t2, h4'] using d.t_eq
      omega
    rw [hdiv]; exact_mod_cast hm1
  · right
    have hdiv : (D.natAbs : ℤ) / 4 = 2 * (d.tOdd : ℤ) := by
      have ht : D.natAbs = 8 * d.tOdd := by simpa [NegFundData.t, NegFundData.t2, h8] using d.t_eq
      omega
    have hm3Z : (d.tOdd : ℤ) % 4 = 3 := by exact_mod_cast hm3
    rw [hdiv]; omega
  · right
    have hdiv : (D.natAbs : ℤ) / 4 = 2 * (d.tOdd : ℤ) := by
      have ht : D.natAbs = 8 * d.tOdd := by simpa [NegFundData.t, NegFundData.t2, hm8] using d.t_eq
      omega
    have hm1Z : (d.tOdd : ℤ) % 4 = 1 := by exact_mod_cast hm1
    rw [hdiv]; omega

/-- Unified component index `μ_D`: `0` when `4 ∣ D`, `1` when `D ≡ 1 (mod 4)`. -/
def muD (D : ℤ) : ℤ := if D % 4 = 0 then 0 else 1

theorem muD_cases (D : ℤ) : muD D = 0 ∨ muD D = 1 := by
  unfold muD; split_ifs <;> simp

theorem dvd_four_t_sq_add_muD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) :
    ((4 * D.natAbs : ℕ) : ℤ) ∣ (D.natAbs : ℤ) ^ 2 + (D.natAbs : ℤ) * muD D := by
  have h4 := hD.emod_four_eq_zero_or_one
  have hD_eq : (D.natAbs : ℤ) = -D := by
    have := Int.ofNat_natAbs_of_nonpos hDneg.le; omega
  unfold muD
  rw [Nat.cast_mul, Nat.cast_ofNat, hD_eq]
  rcases h4 with h0 | h1
  · simp only [h0, ↓reduceIte, mul_zero, add_zero]
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0
    refine ⟨-k, ?_⟩; rw [hk]; ring
  · simp only [show D % 4 ≠ 0 by omega, ↓reduceIte, mul_one]
    have h4' : (4 : ℤ) ∣ -D + 1 := by omega
    obtain ⟨k, hk⟩ := h4'
    refine ⟨k, ?_⟩; nlinarith

/-- On split triangular forms `⟨0, |D|, c⟩`, the `kdD` weight equals `χ_D(c)`. -/
theorem kdD_W_splitTriangularForm {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) (c : ℤ) :
    (kdD D hD hDneg).W (muD D) 0 (D.natAbs : ℤ) c = fundamentalDiscriminantChar D hD c := by
  set d := negFundData hD hDneg
  change d.wOfData (muD D) 0 (D.natAbs : ℤ) c = _
  unfold NegFundData.wOfData
  have hcond : (muD D = 0 ∨ muD D = 1) ∧
      ((4 * d.t : ℕ) : ℤ) ∣ (D.natAbs : ℤ) ^ 2 - 4 * 0 * c + (d.t : ℤ) * muD D := by
    refine ⟨muD_cases D, ?_⟩
    simpa only [NegFundData.t, mul_zero, zero_mul, sub_zero] using dvd_four_t_sq_add_muD hD hDneg
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
  have hD_eq : (D.natAbs : ℤ) = -D := by
    have := Int.ofNat_natAbs_of_nonpos hDneg.le; omega
  have hdisc : (⟨0, (D.natAbs : ℤ), c⟩ : BinaryQuadraticForm ℤ).discrim = D * D := by
    show (D.natAbs : ℤ) ^ 2 - 4 * 0 * c = D * D
    rw [hD_eq]; ring
  rw [d.binaryFormGenusChar_eq_prod_chiForm 0 (D.natAbs : ℤ) c D hD.emod_four_eq_zero_or_one hdisc,
    fundamentalDiscriminantChar_eq_prod_negFundData hD d c]
  simp only [chiForm2, chiFormP, dvd_zero, ↓reduceIte]

end TauTrack.ShimuraKohnen
