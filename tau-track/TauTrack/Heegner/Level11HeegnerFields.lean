import TauTrack.Heegner.Level11HeegnerSystem
import TauTrack.Heegner.Level11Neg19
import TauTrack.Heegner.Level11Neg43
import TauTrack.Index11.FieldsNeg19Neg43

/-!
# Level-11 Heegner point systems over `ℚ(√−19)` and `ℚ(√−43)`

The construction of `TauTrack.Heegner.Level11HeegnerSystem` (`HeegnerBase11`,
`mkRingClassHeegnerPoints`) applied to the two remaining class-number-one imaginary quadratic
fields in which `11` splits.

* `heegnerBaseOfForm`: a `HeegnerBase11` for `K = ℚ[ω]`, `ω² = ω − m`, from a Heegner form
  `[11, 2k − 1, 1]` (`k² − k + m = 11`): `11 = (ω − k)(1 − k − ω)`, the embedding `ω ↦ τ₀`,
  `11τ_Q = τ₀ − k`, so that `⟨1, 11τ_Q⟩ = 𝓞_K` and `⟨11, 11τ_Q⟩ = (ω − k)𝓞_K`.
* `heegnerPoints_11a1_Kneg19`, `heegnerPoints_11a1_Kneg43`: the ring-class Heegner point systems
  with `y_K = (4ω − 9, 4ω + 35)` (`m = 5`, `k = 3`) and `y_K = (8ω + 49, −88ω − 303)` (`m = 11`,
  `k = 1`).
* `kolyvagin_11a1_Kneg19_unconditional`, `kolyvagin_11a1_Kneg43_unconditional`: Kolyvagin's
  theorem for 11a1 at an odd prime `p ≠ 5, 11` inert in `K` that does not divide `y_K`.
-/

noncomputable section

open UpperHalfPlane hiding I
open Complex NumberField IsDedekindDomain WeierstrassCurve
open TauCeti TauCeti.WorkedExamples TauCeti.ModularForm
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.Level11JMap
open TauTrack.Kolyvagin TauTrack.Szpiro.X0Eleven
open scoped NumberField MatrixGroups PeriodPair

namespace TauTrack.Heegner.Level11HeegnerSystem

/-! ### The conjugate of the Heegner point -/

/-- **`P(−τ̄) = T₁₁ − P(τ)` from a slope.** If the line through `P(τ) = (X, Y)` and its complex
conjugate has slope `ℓ` and meets 11a1 again in `−T₁₁ = (16, 60)`, then
`P(−τ̄) = \overline{P(τ)} = T₁₁ − P(τ)`. -/
theorem point11C_negConj_eq_of_slope {τ₁ : ℍ} {ℓ : ℂ}
    (hXne : starRingEnd ℂ (X τ₁) ≠ X τ₁)
    (hℓ : starRingEnd ℂ (Y τ₁) - Y τ₁ = ℓ * (starRingEnd ℂ (X τ₁) - X τ₁))
    (hx : ℓ ^ 2 + 1 - starRingEnd ℂ (X τ₁) - X τ₁ = 16)
    (hy : -(ℓ * (16 - starRingEnd ℂ (X τ₁)) + starRingEnd ℂ (Y τ₁)) - 1 = -61) :
    point11C (negConj τ₁) = T11 - point11C τ₁ := by
  classical
  apply eq_sub_of_add_eq
  rw [point11C_negConj_int, point11C_eq_some, Affine.Point.map_some, T11_eq_some]
  have htoInt : ∀ z : ℂ, (starRingEnd ℂ).toIntAlgHom z = starRingEnd ℂ z := fun _ => rfl
  have hsl : (curve11a2⁄ℂ).toAffine.slope ((starRingEnd ℂ) (X τ₁)) (X τ₁)
      ((starRingEnd ℂ) (Y τ₁)) (Y τ₁) = ℓ := by
    rw [Affine.slope_of_X_ne hXne, div_eq_iff (sub_ne_zero.mpr hXne)]
    exact hℓ
  have ha1 : (curve11a2⁄ℂ).toAffine.a₁ = 0 := by simp [curve11a2]
  have ha2 : (curve11a2⁄ℂ).toAffine.a₂ = -1 := by simp [curve11a2]
  have ha3 : (curve11a2⁄ℂ).toAffine.a₃ = 1 := by simp [curve11a2]
  refine (Affine.Point.add_of_X_ne (W := (curve11a2⁄ℂ).toAffine) hXne).trans ?_
  exact (Affine.Point.some.injEq _ _ _ _ _ _).mpr
    ⟨by
      simp only [htoInt]
      rw [Affine.addX, hsl, ha1, ha2]
      linear_combination hx,
     by
      simp only [htoInt]
      rw [Affine.addY, Affine.negY, Affine.negAddY, Affine.addX, hsl, ha1, ha2, ha3]
      linear_combination hy - ℓ * hx⟩

/-! ### The Heegner base of a form `[11, 2k − 1, 1]` -/

section Generic

open QuadraticAlgebra

variable {a : ℚ}

/-- The embedding `ℚ[ω] → ℂ`, `ω ↦ τ`, for a root `τ` of `X² − X − a`. -/
def ιOfRoot (τ : ℂ) (hτ : τ ^ 2 = τ + a) : QuadraticAlgebra ℚ a 1 →+* ℂ :=
  (QuadraticAlgebra.lift (R := ℚ) (a := a) (b := 1) (A := ℂ)
    ⟨τ, by rw [← sq, hτ, Algebra.smul_def, Algebra.smul_def]; simp; ring⟩).toRingHom

theorem ιOfRoot_apply (τ : ℂ) (hτ : τ ^ 2 = τ + a) (z : QuadraticAlgebra ℚ a 1) :
    ιOfRoot τ hτ z = z.re + z.im * τ := by
  simp [ιOfRoot, Algebra.smul_def]

theorem ιOfRoot_star (τ : ℂ) (hτ : τ ^ 2 = τ + a) (hconj : starRingEnd ℂ τ = 1 - τ)
    (z : QuadraticAlgebra ℚ a 1) :
    ιOfRoot τ hτ (QuadraticAlgebra.starAlgEquiv z) = starRingEnd ℂ (ιOfRoot τ hτ z) := by
  rw [ιOfRoot_apply, ιOfRoot_apply, starAlgEquiv_apply, re_star, im_star]
  simp only [map_add, map_mul, map_ratCast, hconj]
  push_cast
  ring

variable [Fact (∀ r : ℚ, r ^ 2 ≠ a + 1 * r)]

theorem exists_int_coords {m : ℤ} (ha : a = -m) (hsf : Squarefree (4 * m - 1))
    (z : 𝓞 (QuadraticAlgebra ℚ a 1)) :
    ∃ r s : ℤ, (z : QuadraticAlgebra ℚ a 1) = ⟨(r : ℚ), (s : ℚ)⟩ :=
  have hz : IsIntegral ℤ (z : QuadraticAlgebra ℚ a 1) := z.2
  TauTrack.Index11.exists_int_coords_of_isIntegral ha hsf hz

/-- **The Heegner base of a form `[11, 2k − 1, 1]`.** For `K = ℚ[ω]`, `ω² = ω − m`, of class
number one, an integer `k` with `k² − k + m = 11`, the root `τ` of `X² − X + m` in `ℍ` and
`τ₁ ∈ ℍ` with `11τ₁ = τ − k`: the data of `HeegnerBase11` with `π₁₁ = ω − k`, provided
`(X(τ₁), Y(τ₁))` is the image of an integral point `(x, y)` of 11a1 over `K`. -/
def heegnerBaseOfForm {m k : ℤ} (ha : a = -m) (hk : k ^ 2 - k + m = 11)
    (hsf : Squarefree (4 * m - 1))
    [IsGalois ℚ (QuadraticAlgebra ℚ a 1)] [IsTotallyComplex (QuadraticAlgebra ℚ a 1)]
    (hK : Module.finrank ℚ (QuadraticAlgebra ℚ a 1) = 2)
    (hdiscr : NumberField.discr (QuadraticAlgebra ℚ a 1) ≠ -4 ∧
      NumberField.discr (QuadraticAlgebra ℚ a 1) ≠ -3)
    (hCl : Nat.card (Pic (intAddMulOrder (QuadraticAlgebra ℚ a 1) 1)) = 1)
    {τ : ℂ} (hτ : τ ^ 2 = τ + a) (hconj : starRingEnd ℂ τ = 1 - τ) (him : 1 < τ.im)
    (τ₁ : ℍ) (h11 : 11 * (τ₁ : ℂ) = τ - k) {u v : ℤ} (huv : u * (1 - 2 * k) + 11 * v = 1)
    {x y : QuadraticAlgebra ℚ a 1}
    (hns : ((curve11a2⁄ℚ)⁄(QuadraticAlgebra ℚ a 1)).toAffine.Nonsingular x y)
    (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y)
    (hX : ιOfRoot τ hτ x = X τ₁) (hY : ιOfRoot τ hτ y = Y τ₁)
    (hτ₁ : point11C (negConj τ₁) = T11 - point11C τ₁) :
    HeegnerBase11 (QuadraticAlgebra ℚ a 1) hK where
  hdiscr := hdiscr
  hCl := hCl
  ιK := ιOfRoot τ hτ
  galConj := QuadraticAlgebra.starAlgEquiv
  ιK_galConj := ιOfRoot_star τ hτ hconj
  hIm_lower z hz := by
    obtain ⟨r, s, hrs⟩ := exists_int_coords ha hsf z
    have hs0 : s ≠ 0 := by
      intro h0
      apply hz
      refine ⟨r, Subtype.ext ?_⟩
      change (r : QuadraticAlgebra ℚ a 1) = (z : QuadraticAlgebra ℚ a 1)
      rw [hrs, h0]
      ext <;> simp
    have him' : (ιOfRoot τ hτ (z : QuadraticAlgebra ℚ a 1)).im = (s : ℝ) * τ.im := by
      rw [ιOfRoot_apply, hrs]
      simp
    rw [him', abs_mul, abs_of_pos (by linarith : (0 : ℝ) < τ.im)]
    have hs1 : (1 : ℝ) ≤ |(s : ℝ)| := by
      have : (1 : ℤ) ≤ |s| := Int.one_le_abs hs0
      exact_mod_cast this
    nlinarith
  π11 := ⟨⟨((-k : ℤ) : ℚ), ((1 : ℤ) : ℚ)⟩, TauTrack.Index11.isIntegral_mk_int ha _ _⟩
  π11_bar := ⟨⟨((1 - k : ℤ) : ℚ), ((-1 : ℤ) : ℚ)⟩, TauTrack.Index11.isIntegral_mk_int ha _ _⟩
  π11_mul_bar := by
    apply Subtype.ext
    change (⟨((-k : ℤ) : ℚ), ((1 : ℤ) : ℚ)⟩ : QuadraticAlgebra ℚ a 1) *
      ⟨((1 - k : ℤ) : ℚ), ((-1 : ℤ) : ℚ)⟩ = 11
    have hk' : (k : ℚ) ^ 2 - k + m = 11 := by exact_mod_cast hk
    ext
    · simp only [re_mul, QuadraticAlgebra.re_ofNat]
      push_cast
      linear_combination hk' - ha
    · simp only [im_mul, QuadraticAlgebra.im_ofNat]
      push_cast
      ring
  hπ11_bar_eq := by
    change (⟨((1 - k : ℤ) : ℚ), ((-1 : ℤ) : ℚ)⟩ : QuadraticAlgebra ℚ a 1) =
      star (⟨((-k : ℤ) : ℚ), ((1 : ℤ) : ℚ)⟩ : QuadraticAlgebra ℚ a 1)
    ext
    · simp only [re_star]
      push_cast
      ring
    · simp only [im_star]
      push_cast
      ring
  hπ11_cop := by
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
    let π : 𝓞 (QuadraticAlgebra ℚ a 1) :=
      ⟨⟨((-k : ℤ) : ℚ), ((1 : ℤ) : ℚ)⟩, TauTrack.Index11.isIntegral_mk_int ha _ _⟩
    let πb : 𝓞 (QuadraticAlgebra ℚ a 1) :=
      ⟨⟨((1 - k : ℤ) : ℚ), ((-1 : ℤ) : ℚ)⟩, TauTrack.Index11.isIntegral_mk_int ha _ _⟩
    refine ⟨((u : 𝓞 (QuadraticAlgebra ℚ a 1)) + v * πb) * π,
      Ideal.mul_mem_left _ _ (Ideal.subset_span rfl),
      (u : 𝓞 (QuadraticAlgebra ℚ a 1)) * πb, Ideal.mul_mem_left _ _ (Ideal.subset_span rfl), ?_⟩
    apply Subtype.ext
    change (((u : ℤ) : QuadraticAlgebra ℚ a 1) + (v : ℤ) * ⟨((1 - k : ℤ) : ℚ), ((-1 : ℤ) : ℚ)⟩) *
        ⟨((-k : ℤ) : ℚ), ((1 : ℤ) : ℚ)⟩ + (u : ℤ) * ⟨((1 - k : ℤ) : ℚ), ((-1 : ℤ) : ℚ)⟩ = 1
    have hk' : (k : ℚ) ^ 2 - k + m = 11 := by exact_mod_cast hk
    have huv' : (u : ℚ) * (1 - 2 * k) + 11 * v = 1 := by exact_mod_cast huv
    ext
    · simp only [re_mul, im_mul, re_add, im_add, re_intCast, im_intCast, re_one]
      push_cast
      linear_combination huv' + (v : ℚ) * hk' - (v : ℚ) * ha
    · simp only [re_mul, im_mul, re_add, im_add, re_intCast, im_intCast, im_one]
      push_cast
      ring
  τ₁ := τ₁
  yK := .some x y hns
  hyK_C := by
    simp only [AddEquiv.cast_apply,
      Affine.Point.cast_some (curve11a2_baseChange_K (QuadraticAlgebra ℚ a 1)),
      Affine.Point.map_some, point11C_eq_some, Affine.Point.some.injEq]
    exact ⟨hX, hY⟩
  hlat_top := by
    ext z
    constructor
    · intro hz
      obtain ⟨r, s, rfl⟩ := PeriodPair.mem_lattice.mp hz
      refine ⟨(⟨((s - k * r : ℤ) : ℚ), ((r : ℤ) : ℚ)⟩ : QuadraticAlgebra ℚ a 1),
        ⟨⟨⟨((s - k * r : ℤ) : ℚ), ((r : ℤ) : ℚ)⟩, TauTrack.Index11.isIntegral_mk_int ha _ _⟩,
          rfl⟩, ?_⟩
      rw [ιOfRoot_apply]
      simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul]
      push_cast
      linear_combination (-(r : ℂ)) * h11
    · rintro ⟨w, ⟨c, rfl⟩, rfl⟩
      obtain ⟨r, s, hrs⟩ := exists_int_coords ha hsf c
      refine PeriodPair.mem_lattice.mpr ⟨s, r + k * s, ?_⟩
      change _ = ιOfRoot τ hτ (c : QuadraticAlgebra ℚ a 1)
      rw [hrs, ιOfRoot_apply]
      simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul]
      push_cast
      linear_combination (s : ℂ) * h11
  hlat_bot := by
    let π : 𝓞 (QuadraticAlgebra ℚ a 1) :=
      ⟨⟨((-k : ℤ) : ℚ), ((1 : ℤ) : ℚ)⟩, TauTrack.Index11.isIntegral_mk_int ha _ _⟩
    have hk' : (k : ℚ) ^ 2 - k + m = 11 := by exact_mod_cast hk
    ext z
    constructor
    · intro hz
      obtain ⟨r, s, rfl⟩ := PeriodPair.mem_lattice.mp hz
      let c : 𝓞 (QuadraticAlgebra ℚ a 1) :=
        ⟨⟨((r + (1 - k) * s : ℤ) : ℚ), ((-s : ℤ) : ℚ)⟩,
          TauTrack.Index11.isIntegral_mk_int ha _ _⟩
      refine ⟨(π * c : 𝓞 (QuadraticAlgebra ℚ a 1)),
        ⟨π * c, Ideal.mul_mem_right c _ (Ideal.subset_span rfl), rfl⟩, ?_⟩
      have hpc : ((π * c : 𝓞 (QuadraticAlgebra ℚ a 1)) : QuadraticAlgebra ℚ a 1) =
          ⟨((11 * s - k * r : ℤ) : ℚ), ((r : ℤ) : ℚ)⟩ := by
        change (⟨((-k : ℤ) : ℚ), ((1 : ℤ) : ℚ)⟩ : QuadraticAlgebra ℚ a 1) *
          ⟨((r + (1 - k) * s : ℤ) : ℚ), ((-s : ℤ) : ℚ)⟩ = _
        ext
        · simp only [re_mul]
          push_cast
          linear_combination (s : ℚ) * hk' - (s : ℚ) * ha
        · simp only [im_mul]
          push_cast
          ring
      change ιOfRoot τ hτ ((π * c : 𝓞 (QuadraticAlgebra ℚ a 1)) : QuadraticAlgebra ℚ a 1) = _
      rw [hpc, ιOfRoot_apply]
      simp only [PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0,
        UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂]
      push_cast
      linear_combination (-(r : ℂ)) * h11
    · rintro ⟨w, ⟨c', hc', rfl⟩, rfl⟩
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hc'
      obtain ⟨r, s, hrs⟩ := exists_int_coords ha hsf c
      refine PeriodPair.mem_lattice.mpr ⟨r + (1 - k) * s, -s, ?_⟩
      have hpc : ((π * c : 𝓞 (QuadraticAlgebra ℚ a 1)) : QuadraticAlgebra ℚ a 1) =
          ⟨((-k * r - m * s : ℤ) : ℚ), ((r + (1 - k) * s : ℤ) : ℚ)⟩ := by
        change (⟨((-k : ℤ) : ℚ), ((1 : ℤ) : ℚ)⟩ : QuadraticAlgebra ℚ a 1) *
          (c : QuadraticAlgebra ℚ a 1) = _
        rw [hrs]
        ext
        · simp only [re_mul]
          push_cast
          linear_combination (s : ℚ) * ha
        · simp only [im_mul]
          push_cast
          ring
      change _ = ιOfRoot τ hτ ((π * c : 𝓞 (QuadraticAlgebra ℚ a 1)) : QuadraticAlgebra ℚ a 1)
      rw [hpc, ιOfRoot_apply]
      simp only [PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0,
        UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂]
      push_cast
      have hk'' : (k : ℂ) ^ 2 - k + m = 11 := by exact_mod_cast hk
      linear_combination ((r : ℂ) + (1 - k) * s) * h11 + (s : ℂ) * hk''
  hconj_τ₁ := hτ₁
  hyK_int := ⟨x, y, hns, rfl, hx, hy⟩

end Generic


/-! ### `i√d` -/

section Concrete

open TauTrack.Index11 TauTrack.Heegner.Level11Neg19 TauTrack.Heegner.Level11Neg43

attribute [local instance] TauTrack.Index11.fact_neg19 TauTrack.Index11.fact_neg43
attribute [local instance] isGalois_Kneg19 isTotallyComplex_Kneg19
attribute [local instance] isGalois_Kneg43 isTotallyComplex_Kneg43

private theorem sqrtI_sq {d : ℝ} (hd : 0 ≤ d) : (I * Real.sqrt d : ℂ) ^ 2 = -d := by
  rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt hd]
  ring

private theorem sqrtI_ne_zero {d : ℝ} (hd : 0 < d) : (I * Real.sqrt d : ℂ) ≠ 0 :=
  mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hd).ne')

/-! ### The Heegner base of `ℚ(√−19)` -/

private theorem tau0Neg19_sq :
    (tau0Neg19 : ℂ) ^ 2 = (tau0Neg19 : ℂ) + ((-5 : ℚ) : ℂ) := by
  have h := sqrtI_sq (d := 19) (by norm_num)
  rw [coe_tau0Neg19]
  push_cast at h ⊢
  linear_combination (1 / 4 : ℂ) * h

private theorem tau0Neg19_conj : starRingEnd ℂ (tau0Neg19 : ℂ) = 1 - (tau0Neg19 : ℂ) := by
  rw [coe_tau0Neg19]
  simp only [map_div₀, map_add, map_mul, map_one, map_ofNat, conj_I, conj_ofReal]
  ring

private theorem tau0Neg19_im : 1 < (tau0Neg19 : ℂ).im := by
  have h : (2 : ℝ) < Real.sqrt 19 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [coe_tau0Neg19]
  simp
  linarith

private theorem ιNeg19_omega :
    ιOfRoot (tau0Neg19 : ℂ) tau0Neg19_sq (QuadraticAlgebra.omega : Kneg19) = tau0Neg19 := by
  rw [ιOfRoot_apply]
  simp

private theorem conj_X_tauQNeg19 :
    starRingEnd ℂ (X tauQNeg19) = -7 - 2 * (I * Real.sqrt 19) := by
  rw [X_tauQNeg19]
  simp only [map_add, map_neg, map_mul, map_ofNat, conj_I, conj_ofReal]
  ring

private theorem conj_Y_tauQNeg19 :
    starRingEnd ℂ (Y tauQNeg19) = 37 - 2 * (I * Real.sqrt 19) := by
  rw [Y_tauQNeg19]
  simp only [map_add, map_mul, map_ofNat, conj_I, conj_ofReal]
  ring

/-- The Heegner base of `K = ℚ(√−19)`: `11 = (ω − 3)(-2 − ω)`, `τ₁ = τ_Q` the root of
`[11, 5, 1]`, `y_K = (4ω − 9, 4ω + 35)`. -/
def heegnerBase_Kneg19 : HeegnerBase11 Kneg19 finrank_Kneg19 :=
  heegnerBaseOfForm (m := 5) (k := 3) (by norm_num) (by norm_num)
    (by
      rw [show (4 * 5 - 1 : ℤ) = 19 by norm_num]
      exact (Int.prime_iff_natAbs_prime.mpr (by norm_num)).squarefree)
    finrank_Kneg19 (by rw [discr_Kneg19]; norm_num)
    (by
      rw [card_pic_intAddMulOrder_one, Nat.card_eq_fintype_card]
      exact TauCeti.NumberField.classNumber_eq_one_of_mem_heegnerDiscriminants
        finrank_Kneg19 discr_Kneg19 (by simp))
    tau0Neg19_sq tau0Neg19_conj tau0Neg19_im tauQNeg19
    (by
      rw [coe_tauQNeg19, coe_tau0Neg19]
      push_cast
      ring)
    (u := 2) (v := 1) (by norm_num)
    (x := 4 * QuadraticAlgebra.omega - 9) (y := 4 * QuadraticAlgebra.omega + 35)
    (nonsingular_heegner_neg19 omega_sq_neg19)
    (by
      have h : (4 * QuadraticAlgebra.omega - 9 : Kneg19) = ⟨((-9 : ℤ) : ℚ), ((4 : ℤ) : ℚ)⟩ := by
        ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
      rw [h]
      exact isIntegral_mk_int (m := 5) (by norm_num) _ _)
    (by
      have h : (4 * QuadraticAlgebra.omega + 35 : Kneg19) = ⟨((35 : ℤ) : ℚ), ((4 : ℤ) : ℚ)⟩ := by
        ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
      rw [h]
      exact isIntegral_mk_int (m := 5) (by norm_num) _ _)
    (by
      rw [X_tauQNeg19]
      simp only [map_sub, map_mul, map_ofNat, ιNeg19_omega]
      rw [coe_tau0Neg19]
      ring)
    (by
      rw [Y_tauQNeg19]
      simp only [map_add, map_mul, map_ofNat, ιNeg19_omega]
      rw [coe_tau0Neg19]
      ring)
    (point11C_negConj_eq_of_slope (ℓ := 1)
      (by
        rw [conj_X_tauQNeg19, X_tauQNeg19]
        intro h
        exact sqrtI_ne_zero (d := 19) (by norm_num) (by linear_combination (-1 / 4 : ℂ) * h))
      (by rw [conj_X_tauQNeg19, conj_Y_tauQNeg19, X_tauQNeg19, Y_tauQNeg19]; ring)
      (by rw [conj_X_tauQNeg19, X_tauQNeg19]; ring)
      (by rw [conj_X_tauQNeg19, conj_Y_tauQNeg19]; ring))

/-! ### The Heegner base of `ℚ(√−43)` -/

private theorem tau0Neg43_sq :
    (tau0Neg43 : ℂ) ^ 2 = (tau0Neg43 : ℂ) + ((-11 : ℚ) : ℂ) := by
  have h := sqrtI_sq (d := 43) (by norm_num)
  rw [coe_tau0Neg43]
  push_cast at h ⊢
  linear_combination (1 / 4 : ℂ) * h

private theorem tau0Neg43_conj : starRingEnd ℂ (tau0Neg43 : ℂ) = 1 - (tau0Neg43 : ℂ) := by
  rw [coe_tau0Neg43]
  simp only [map_div₀, map_add, map_mul, map_one, map_ofNat, conj_I, conj_ofReal]
  ring

private theorem tau0Neg43_im : 1 < (tau0Neg43 : ℂ).im := by
  have h : (2 : ℝ) < Real.sqrt 43 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [coe_tau0Neg43]
  simp
  linarith

private theorem ιNeg43_omega :
    ιOfRoot (tau0Neg43 : ℂ) tau0Neg43_sq (QuadraticAlgebra.omega : Kneg43) = tau0Neg43 := by
  rw [ιOfRoot_apply]
  simp

private theorem conj_X_tauQNeg43 :
    starRingEnd ℂ (X tauQNeg43) = 53 - 4 * (I * Real.sqrt 43) := by
  rw [X_tauQNeg43]
  simp only [map_add, map_mul, map_ofNat, conj_I, conj_ofReal]
  ring

private theorem conj_Y_tauQNeg43 :
    starRingEnd ℂ (Y tauQNeg43) = -347 + 44 * (I * Real.sqrt 43) := by
  rw [Y_tauQNeg43]
  simp only [map_sub, map_neg, map_mul, map_ofNat, conj_I, conj_ofReal]
  ring

/-- The Heegner base of `K = ℚ(√−43)`: `11 = (ω − 1)(0 − ω)`, `τ₁ = τ_Q` the root of
`[11, 1, 1]`, `y_K = (8ω + 49, −88ω − 303)`. -/
def heegnerBase_Kneg43 : HeegnerBase11 Kneg43 finrank_Kneg43 :=
  heegnerBaseOfForm (m := 11) (k := 1) (by norm_num) (by norm_num)
    (by
      rw [show (4 * 11 - 1 : ℤ) = 43 by norm_num]
      exact (Int.prime_iff_natAbs_prime.mpr (by norm_num)).squarefree)
    finrank_Kneg43 (by rw [discr_Kneg43]; norm_num)
    (by
      rw [card_pic_intAddMulOrder_one, Nat.card_eq_fintype_card]
      exact TauCeti.NumberField.classNumber_eq_one_of_mem_heegnerDiscriminants
        finrank_Kneg43 discr_Kneg43 (by simp))
    tau0Neg43_sq tau0Neg43_conj tau0Neg43_im tauQNeg43
    (by
      rw [coe_tauQNeg43, coe_tau0Neg43]
      push_cast
      ring)
    (u := -1) (v := 0) (by norm_num)
    (x := 8 * QuadraticAlgebra.omega + 49) (y := -88 * QuadraticAlgebra.omega - 303)
    (nonsingular_heegner_neg43 omega_sq_neg43)
    (by
      have h : (8 * QuadraticAlgebra.omega + 49 : Kneg43) = ⟨((49 : ℤ) : ℚ), ((8 : ℤ) : ℚ)⟩ := by
        ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
      rw [h]
      exact isIntegral_mk_int (m := 11) (by norm_num) _ _)
    (by
      have h : (-88 * QuadraticAlgebra.omega - 303 : Kneg43) =
          ⟨((-303 : ℤ) : ℚ), ((-88 : ℤ) : ℚ)⟩ := by
        ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
      rw [h]
      exact isIntegral_mk_int (m := 11) (by norm_num) _ _)
    (by
      rw [X_tauQNeg43]
      simp only [map_add, map_mul, map_ofNat, ιNeg43_omega]
      rw [coe_tau0Neg43]
      ring)
    (by
      rw [Y_tauQNeg43]
      simp only [map_sub, map_neg, map_mul, map_ofNat, ιNeg43_omega]
      rw [coe_tau0Neg43]
      ring)
    (point11C_negConj_eq_of_slope (ℓ := -11)
      (by
        rw [conj_X_tauQNeg43, X_tauQNeg43]
        intro h
        exact sqrtI_ne_zero (d := 43) (by norm_num) (by linear_combination (-1 / 8 : ℂ) * h))
      (by rw [conj_X_tauQNeg43, conj_Y_tauQNeg43, X_tauQNeg43, Y_tauQNeg43]; ring)
      (by rw [conj_X_tauQNeg43, X_tauQNeg43]; ring)
      (by rw [conj_X_tauQNeg43, conj_Y_tauQNeg43]; ring))

/-! ### Exported ring-class Heegner systems and Kolyvagin's theorem -/

/-- Ring-class Heegner point system for `11a1` over `K = ℚ(√−19)` with
`y_K = (4ω − 9, 4ω + 35)`. -/
def heegnerPoints_11a1_Kneg19 (σ₀ : Kneg19 →ₐ[ℚ] SeparableClosure ℚ)
    (p : ℕ) [Fact p.Prime] :
    RingClassHeegnerPoints finrank_Kneg19 (by rw [discr_Kneg19]; norm_num) σ₀ (curve11a2⁄ℚ) p
      badPrimes11 hasGoodReductionAt_curve11a2_of_not_mem_badPrimes11 (-1)
      (heegnerPointNeg19 omega_sq_neg19) :=
  mkRingClassHeegnerPoints heegnerBase_Kneg19 σ₀ p

/-- Ring-class Heegner point system for `11a1` over `K = ℚ(√−43)` with
`y_K = (8ω + 49, −88ω − 303)`. -/
def heegnerPoints_11a1_Kneg43 (σ₀ : Kneg43 →ₐ[ℚ] SeparableClosure ℚ)
    (p : ℕ) [Fact p.Prime] :
    RingClassHeegnerPoints finrank_Kneg43 (by rw [discr_Kneg43]; norm_num) σ₀ (curve11a2⁄ℚ) p
      badPrimes11 hasGoodReductionAt_curve11a2_of_not_mem_badPrimes11 (-1)
      (heegnerPointNeg43 omega_sq_neg43) :=
  mkRingClassHeegnerPoints heegnerBase_Kneg43 σ₀ p

/-- **Kolyvagin's theorem for `11a1` over `ℚ(√−19)`**: for any odd prime `p ≠ 5, 11` inert in
`ℚ(√−19)` such that `y_K = (4ω − 9, 4ω + 35) ∉ p · 11a1(ℚ(√−19))`, we have `rank 11a1(ℚ) = 0`
and `Ш(11a1/ℚ)[p] = 0`. -/
theorem kolyvagin_11a1_Kneg19_unconditional {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hp11 : p ≠ 11) (hjac : jacobiSym (NumberField.discr Kneg19) p = -1)
    (h5 : ∀ Q : ((curve11a2⁄ℚ)⁄Kneg19).toAffine.Point,
      p • Q ≠ heegnerPointNeg19 omega_sq_neg19) :
    Module.finrank ℤ (curve11a2⁄ℚ).toAffine.Point = 0 ∧
      AddSubgroup.torsionBy (curve11a2⁄ℚ).sha p = ⊥ :=
  let σ₀ : Kneg19 →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  kolyvagin_11a1_of_heegnerPoints finrank_Kneg19 (by rw [discr_Kneg19]; norm_num)
    (by rw [discr_Kneg19]; norm_num) σ₀ hp2 hp5 hp11 hjac finite_badPrimes11
    (heegnerPoints_11a1_Kneg19 σ₀ p) h5

/-- **Kolyvagin's theorem for `11a1` over `ℚ(√−43)`**: for any odd prime `p ≠ 5, 11` inert in
`ℚ(√−43)` such that `y_K = (8ω + 49, −88ω − 303) ∉ p · 11a1(ℚ(√−43))`, we have
`rank 11a1(ℚ) = 0` and `Ш(11a1/ℚ)[p] = 0`. -/
theorem kolyvagin_11a1_Kneg43_unconditional {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hp11 : p ≠ 11) (hjac : jacobiSym (NumberField.discr Kneg43) p = -1)
    (h5 : ∀ Q : ((curve11a2⁄ℚ)⁄Kneg43).toAffine.Point,
      p • Q ≠ heegnerPointNeg43 omega_sq_neg43) :
    Module.finrank ℤ (curve11a2⁄ℚ).toAffine.Point = 0 ∧
      AddSubgroup.torsionBy (curve11a2⁄ℚ).sha p = ⊥ :=
  let σ₀ : Kneg43 →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  kolyvagin_11a1_of_heegnerPoints finrank_Kneg43 (by rw [discr_Kneg43]; norm_num)
    (by rw [discr_Kneg43]; norm_num) σ₀ hp2 hp5 hp11 hjac finite_badPrimes11
    (heegnerPoints_11a1_Kneg43 σ₀ p) h5

end Concrete

end TauTrack.Heegner.Level11HeegnerSystem
