import TauTrack.ShimuraKohnen.KohnenZagierAveraged

/-!
# Kohnen–Zagier in a space of dimension two: weight `24`

The first level-one weight with two normalised Hecke eigenforms is `24 = 2λ`, `λ = 12`; the plus
space `S⁺_{25/2}` is the even-`λ` model `PosPlusCuspForm 12`.

## What is proved here without hypotheses

* **A basis of `S⁺_{25/2}` and Kohnen's isomorphism by a `2 × 2` determinant.**  `E₄ h₈` and
  `E₆ h₆` have `(c(1), c(4)) = (1, 88)` and `(1, −56)`; a form with `c(1) = c(4) = 0` is zero
  (`PosPlusSpace.eq_zero_of_coeff_one_four_eq_zero`), so `H ↦ (c_H(1), c_H(4))` is an isomorphism
  `S⁺_{25/2} ≅ ℂ²` (`eq_ofCoeffs`, `finrank_posPlusCuspForm_twelve`).  The first Shimura lift
  `Φ₁` has `a₁ = C c(1)` and `a₂ = C (c(4) + 2¹¹ c(1))`, and two coefficients decide in `S₂₄`
  (Sturm), so `Φ₁ : S⁺_{25/2} → S₂₄` is injective, and it hits every normalised eigenform:
  `kohnenForm f` is the form with `c(1) = 1`, `c(4) = a_f(2) − 2¹¹`, and
  `Φ₁ (kohnenForm f) = C f` (`S1_kohnenForm`).
* **Two eigenforms with different `a(2)`** (`card_newform_twentyFour`, `coeff_two_injective`).

## The analytic input and what follows from it

The Petersson product on the plus space sees the two Kohnen forms as orthogonal only through an
analytic identity that relates two different Poincaré series.  We use the fourth Fourier
coefficient of the adjoint lift,

`AdjointFourierFour j`:  for a `T₂`-eigenform `f` of weight `4j` with eigenvalue `a`, the
`e(τ)`-coefficient of the `μ = 0` component of `Φ₁* f` is `(a − 2^{2j−1})` times the
`e(τ/4)`-coefficient of the `μ = 1` component (the latter is `bAdjPos j 1 f`, in Lean).

It is the statement that Shintani's cycle integrals over the forms of discriminant `4` are the
`T₂`-image of those of discriminant `1`.  It is proved for every `j` in `AdjointFourierFour.lean`
(`AdjointFourierFour.adjointFourierFour`); the theorems below take it as an argument, and the
versions without argument (`kohnenForm_orthogonal`, `kohnenZagier_weight24_at_one`,
`L_weight24_central_value_pos`, `kohnenZagier_weight24_of_relation`) are stated there.  From it:

* `plusInnerPos_kohnenForm_of_ne`: the two Kohnen forms are orthogonal.  The reproducing property
  at the two frequencies `1` and `4` gives two linear relations on the Gram matrix; with
  `a₁(2) ≠ a₂(2)` they force the off-diagonal entry to vanish.
* `kohnenZagier_weight24_one`: `1/⟨g, g⟩ = (11!/π¹²) L(f, 12)/⟨f, f⟩` for each of the two
  eigenforms `f`, `g = kohnenForm f`; hence `L(f, 12) > 0` (`L_weight24_central_pos`).
* `kohnenZagier_weight24`: for a fundamental `D > 0` at which the two Kohnen forms satisfy
  Kohnen's relation `c(4D) = (a_f(2) − χ_D(2) 2¹¹) c(D)`,
  `|c_g(D)|²/⟨g, g⟩ = (11!/π¹²) D^{23/2} L(f ⊗ χ_D, 12)/⟨f, f⟩`.

Sources: Kohnen, *Math. Ann.* 248 (1980); Kohnen–Zagier, *Invent. Math.* 64 (1981); Shintani,
*Nagoya Math. J.* 58 (1975) (recalled).
-/

open Complex Filter Topology Set MeasureTheory ModularForm
open UpperHalfPlane hiding I
open scoped Real ComplexConjugate MatrixGroups ModularForm

namespace TauTrack.ShimuraKohnen.Weight24

open TauCeti HeckeRing.GL2
open TauCeti.Multiquadratic
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Braiding.Metaplectic TauTrack.Braiding.RankOneCondense
open TauTrack.ShimuraKohnen.PosPlusSpace TauTrack.ShimuraKohnen.PoincarePos
open TauTrack.ShimuraKohnen.TwistPosAllD TauTrack.ShimuraKohnen.AdjointPosAllD
open TauTrack.ShimuraKohnen.Averaged

noncomputable local instance newformDecEq :
    DecidableEq (Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) := Classical.decEq _

/-! ## The coefficient functionals on `S_k` -/

/-- The `n`-th coefficient functional on `S_k(SL₂(ℤ))`. -/
noncomputable def coeffₗ (k : ℤ) (n : ℕ) : CuspForm 𝒮ℒ k →ₗ[ℂ] ℂ where
  toFun g := (qExpansion 1 g).coeff n
  map_add' g₁ g₂ := by
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL g₁ g₂,
      map_add]
  map_smul' c g := by
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c g,
      map_smul, RingHom.id_apply]

theorem coeffₗ_apply (k : ℤ) (n : ℕ) (g : CuspForm 𝒮ℒ k) :
    coeffₗ k n g = (qExpansion 1 g).coeff n := rfl

/-- Two coefficients decide in `S₂₄`. -/
theorem eq_of_coeff_one_two {F G : CuspForm 𝒮ℒ ((2 * (2 * 6) : ℕ) : ℤ)}
    (h1 : (qExpansion 1 F).coeff 1 = (qExpansion 1 G).coeff 1)
    (h2 : (qExpansion 1 F).coeff 2 = (qExpansion 1 G).coeff 2) : F = G := by
  refine sub_eq_zero.mp (cuspForm_eq_zero_of_coeff_one_two (by decide) _ ?_ ?_)
  · rw [← coeffₗ_apply, map_sub, coeffₗ_apply, coeffₗ_apply, h1, sub_self]
  · rw [← coeffₗ_apply, map_sub, coeffₗ_apply, coeffₗ_apply, h2, sub_self]

/-! ## The plus space `S⁺_{25/2}` -/

/-- `E₄ h₈ ∈ S⁺_{25/2}`. -/
noncomputable def gA : PosPlusCuspForm (2 * 6) := mulE4 hEight

/-- `E₆ h₆ ∈ S⁺_{25/2}`. -/
noncomputable def gB : PosPlusCuspForm (2 * 6) := mulE6 hSix

theorem gA_coeff_one : gA.coeff 1 = 1 := (mulE4_coeff_one hEight).trans hEight_coeff_one
theorem gA_coeff_four : gA.coeff 4 = 88 := (mulE4_coeff_four hEight).trans hEight_coeff_four
theorem gB_coeff_one : gB.coeff 1 = 1 := (mulE6_coeff_one hSix).trans hSix_coeff_one
theorem gB_coeff_four : gB.coeff 4 = -56 := (mulE6_coeff_four hSix).trans hSix_coeff_four

/-- The form of `S⁺_{25/2}` with prescribed `c(1)` and `c(4)`. -/
noncomputable def ofCoeffs (c1 c4 : ℂ) : PosPlusCuspForm (2 * 6) :=
  ((c4 + 56 * c1) / 144) • gA + ((88 * c1 - c4) / 144) • gB

theorem ofCoeffs_coeff_one (c1 c4 : ℂ) : (ofCoeffs c1 c4).coeff 1 = c1 := by
  simp only [ofCoeffs, PosPlusCuspForm.add_coeff, PosPlusCuspForm.smul_coeff, gA_coeff_one,
    gB_coeff_one]
  ring

theorem ofCoeffs_coeff_four (c1 c4 : ℂ) : (ofCoeffs c1 c4).coeff 4 = c4 := by
  simp only [ofCoeffs, PosPlusCuspForm.add_coeff, PosPlusCuspForm.smul_coeff, gA_coeff_four,
    gB_coeff_four]
  ring

/-- Two coefficients decide in `S⁺_{25/2}`. -/
theorem eq_of_coeff_one_four {F G : PosPlusCuspForm (2 * 6)} (h1 : F.coeff 1 = G.coeff 1)
    (h4 : F.coeff 4 = G.coeff 4) : F = G := by
  refine sub_eq_zero.mp (eq_zero_of_coeff_one_four_eq_zero (F - G) ?_ ?_)
  · rw [PosPlusCuspForm.sub_coeff, h1, sub_self]
  · rw [PosPlusCuspForm.sub_coeff, h4, sub_self]

/-- **Kohnen's isomorphism by a `2 × 2` determinant**: every form of `S⁺_{25/2}` is the
combination of `E₄ h₈` and `E₆ h₆` with its own `c(1)` and `c(4)`. -/
theorem eq_ofCoeffs (F : PosPlusCuspForm (2 * 6)) : F = ofCoeffs (F.coeff 1) (F.coeff 4) :=
  eq_of_coeff_one_four (ofCoeffs_coeff_one _ _).symm (ofCoeffs_coeff_four _ _).symm

theorem gA_gB_linearIndependent : LinearIndependent ℂ ![gA, gB] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 := congrArg (fun F : PosPlusCuspForm (2 * 6) ↦ F.coeff 1) h
  have h4 := congrArg (fun F : PosPlusCuspForm (2 * 6) ↦ F.coeff 4) h
  simp only [PosPlusCuspForm.add_coeff, PosPlusCuspForm.smul_coeff, gA_coeff_one, gB_coeff_one,
    gA_coeff_four, gB_coeff_four, PosPlusCuspForm.zero_coeff] at h1 h4
  constructor
  · linear_combination (56 / 144 : ℂ) * h1 + (1 / 144 : ℂ) * h4
  · linear_combination (88 / 144 : ℂ) * h1 - (1 / 144 : ℂ) * h4

/-- **`dim S⁺_{25/2} = 2`.** -/
theorem finrank_posPlusCuspForm_twelve : Module.finrank ℂ (PosPlusCuspForm (2 * 6)) = 2 := by
  have hspan : Submodule.span ℂ (Set.range ![gA, gB]) = ⊤ := by
    refine eq_top_iff.mpr fun F _ ↦ ?_
    rw [eq_ofCoeffs F, ofCoeffs]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have h := finrank_span_eq_card gA_gB_linearIndependent
  rw [hspan, finrank_top, Fintype.card_fin] at h
  exact h

/-! ## The first Shimura lift at weight `24` -/

/-- `Φ₁ : S⁺_{25/2} → S₂₄`. -/
noncomputable def S1 :
    PosPlusCuspForm (2 * 6) →ₗ[ℂ] CuspForm 𝒮ℒ ((2 * (2 * 6) : ℕ) : ℤ) :=
  shkLinPos Int.isFundamentalDiscr_one zero_lt_one (by norm_num) (even_two_mul 6)

/-- The constant `C = 2 (2i)¹²` of the lift. -/
noncomputable def liftC : ℂ := liftCDPos 1 (2 * 6)

theorem liftC_ne_zero : liftC ≠ 0 := liftCDPos_ne_zero one_pos _

theorem coeff_one_S1 (H : PosPlusCuspForm (2 * 6)) :
    (qExpansion 1 (S1 H)).coeff 1 = liftC * H.coeff 1 := by
  have h := coeff_shkLinPos Int.isFundamentalDiscr_one zero_lt_one (lam := 2 * 6) (by norm_num)
    (even_two_mul 6) H 1
  rw [Nat.cast_one, liftCoeffPos_one] at h
  exact h

theorem chiOne_eq_one (x : ZMod (1 : ℤ).natAbs) :
    ((fundamentalDiscriminantChar 1 Int.isFundamentalDiscr_one x : ℤ) : ℂ) = 1 := by
  have hsub : Subsingleton (ZMod 1) := inferInstanceAs (Subsingleton (Fin 1))
  have hx : x = 1 := Subsingleton.elim (α := ZMod 1) x 1
  rw [hx, map_one, Int.cast_one]

theorem coeff_two_S1 (H : PosPlusCuspForm (2 * 6)) :
    (qExpansion 1 (S1 H)).coeff 2 = liftC * (H.coeff 4 + 2 ^ 11 * H.coeff 1) := by
  have h : (qExpansion 1 (S1 H)).coeff 2 =
      liftCoeffPos 1 Int.isFundamentalDiscr_one H ((2 : ℕ) : ℤ) :=
    coeff_shkLinPos Int.isFundamentalDiscr_one zero_lt_one (lam := 2 * 6) (by norm_num)
      (even_two_mul 6) H 2
  have hda : (2 : ℕ).divisorsAntidiagonal = {(1, 2), (2, 1)} := by decide
  have hpos : (0 : ℤ) < ((2 : ℕ) : ℤ) := by norm_num
  rw [h, liftCoeffPos]
  simp only [hpos, ↓reduceIte]
  rw [show (((2 : ℕ) : ℤ)).toNat = 2 from rfl, hda, Finset.sum_pair (by decide)]
  simp only [chiOne_eq_one]
  change liftC * _ = _
  norm_num

theorem S1_injective : Function.Injective S1 := by
  refine (injective_iff_map_eq_zero S1).mpr fun H hH ↦ ?_
  have h1 := coeff_one_S1 H
  have h2 := coeff_two_S1 H
  have hz : ∀ n, (qExpansion 1 (S1 H)).coeff n = 0 := fun n ↦ by
    rw [← coeffₗ_apply, hH, map_zero]
  rw [hz] at h1 h2
  have hc1 : H.coeff 1 = 0 := (mul_eq_zero.mp h1.symm).resolve_left liftC_ne_zero
  have hc4 : H.coeff 4 + 2 ^ 11 * H.coeff 1 = 0 :=
    (mul_eq_zero.mp h2.symm).resolve_left liftC_ne_zero
  rw [hc1, mul_zero, add_zero] at hc4
  exact eq_zero_of_coeff_one_four_eq_zero H hc1 hc4

/-! ## The two eigenforms of weight `24` and their Kohnen forms -/

/-- The normalised eigenform as a cusp form of level one. -/
noncomputable abbrev nf (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    CuspForm 𝒮ℒ ((2 * (2 * 6) : ℕ) : ℤ) :=
  levelOneNewformBasis _ f

/-- The second coefficient `a_f(2)`. -/
noncomputable def a2 (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) : ℂ :=
  (qExpansion 1 (nf f)).coeff 2

theorem a2_im (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) : (a2 f).im = 0 :=
  im_coeff_newformBasis f 2

theorem conj_a2 (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) : conj (a2 f) = a2 f :=
  Complex.conj_eq_iff_im.mpr (a2_im f)

/-- **Multiplicity one at weight `24` through `a(2)`.** -/
theorem coeff_two_injective {f f' : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)} (h : a2 f = a2 f') :
    f = f' :=
  (levelOneNewformBasis _).injective
    (eq_of_coeff_one_two ((coeff_one_newformBasis f).trans (coeff_one_newformBasis f').symm) h)

/-- `T₂` acts on a normalised eigenform by `a_f(2)`. -/
theorem heckeT_two_nf (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    heckeTCuspLevelOne ((2 * (2 * 6) : ℕ) : ℤ) 2 (nf f) = a2 f • nf f := by
  rw [heckeTCuspLevelOne_levelOneNewformBasis, a2, coeff_newformBasis]

/-- **`dim S₂₄ = 2`.** -/
theorem finrank_cuspForm_twentyFour :
    Module.finrank ℂ (CuspForm 𝒮ℒ ((2 * (2 * 6) : ℕ) : ℤ)) = 2 := by
  have hr := ModularForm.dimension_level_one 12 ⟨6, rfl⟩
  have h12 : ¬ (12 ≡ 2 [MOD 12]) := by decide
  simp only [h12, ↓reduceIte] at hr
  rw [LinearEquiv.finrank_eq CuspForm.discriminantEquiv,
    show ((2 * (2 * 6) : ℕ) : ℤ) - 12 = ((12 : ℕ) : ℤ) by norm_num]
  exact Module.finrank_eq_of_rank_eq (by exact_mod_cast hr)

/-- **There are exactly two normalised eigenforms of weight `24`.** -/
theorem card_newform_twentyFour : Fintype.card (Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) = 2 := by
  rw [← Module.finrank_eq_card_basis (levelOneNewformBasis _), finrank_cuspForm_twentyFour]

theorem exists_two_newforms :
    ∃ f₁ f₂ : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ), f₁ ≠ f₂ ∧
      (Finset.univ : Finset (Newform 1 ((2 * (2 * 6) : ℕ) : ℤ))) = {f₁, f₂} := by
  have h := card_newform_twentyFour
  rw [← Finset.card_univ] at h
  exact Finset.card_eq_two.mp h

/-- **The Kohnen form of a weight-`24` eigenform**: the form of `S⁺_{25/2}` with `c(1) = 1` and
`c(4) = a_f(2) − 2¹¹`. -/
noncomputable def kohnenForm (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) : PosPlusCuspForm (2 * 6) :=
  ofCoeffs 1 (a2 f - 2 ^ 11)

theorem kohnenForm_coeff_one (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    (kohnenForm f).coeff 1 = 1 := ofCoeffs_coeff_one _ _

theorem kohnenForm_coeff_four (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    (kohnenForm f).coeff 4 = a2 f - 2 ^ 11 := ofCoeffs_coeff_four _ _

theorem kohnenForm_ne_zero (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) : kohnenForm f ≠ 0 := by
  intro h
  have h1 := kohnenForm_coeff_one f
  rw [h, PosPlusCuspForm.zero_coeff] at h1
  exact zero_ne_one h1

/-- **The Shimura lift of the Kohnen form is the eigenform**: `Φ₁(g_f) = C f`. -/
theorem S1_kohnenForm (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    S1 (kohnenForm f) = liftC • nf f := by
  refine eq_of_coeff_one_two ?_ ?_
  · rw [coeff_one_S1, kohnenForm_coeff_one, ← coeffₗ_apply, map_smul, coeffₗ_apply,
      coeff_one_newformBasis, smul_eq_mul]
  · rw [coeff_two_S1, kohnenForm_coeff_one, kohnenForm_coeff_four, ← coeffₗ_apply, map_smul,
      coeffₗ_apply, smul_eq_mul, a2]
    ring

/-! ## Expansions in the two eigenforms -/

section TwoForms

variable {f₁ f₂ : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)} (hne : f₁ ≠ f₂)
  (huniv : (Finset.univ : Finset (Newform 1 ((2 * (2 * 6) : ℕ) : ℤ))) = {f₁, f₂})

include hne huniv

/-- The eigen-expansion in `S₂₄`. -/
theorem cuspForm_eq_sum_two (F : CuspForm 𝒮ℒ ((2 * (2 * 6) : ℕ) : ℤ)) :
    F = (CuspForm.peterssonInnerFd (nf f₁) F / (petOne (nf f₁) : ℂ)) • nf f₁ +
      (CuspForm.peterssonInnerFd (nf f₂) F / (petOne (nf f₂) : ℂ)) • nf f₂ := by
  have h := (levelOneNewformBasis ((2 * (2 * 6) : ℕ) : ℤ)).sum_repr F
  rw [huniv, Finset.sum_pair hne] at h
  have hr : ∀ f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ),
      (levelOneNewformBasis ((2 * (2 * 6) : ℕ) : ℤ)).repr F f =
        CuspForm.peterssonInnerFd (nf f) F / (petOne (nf f) : ℂ) := fun f ↦ by
    have hp : (petOne (nf f) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (petOne_newformBasis_pos f).ne'
    rw [eq_div_iff hp]
    exact repr_newformBasis_mul_petOne F f
  rw [hr, hr] at h
  exact h.symm

/-- The coordinate of a plus form along the Kohnen form of `f`. -/
noncomputable def coord (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) (H : PosPlusCuspForm (2 * 6)) : ℂ :=
  CuspForm.peterssonInnerFd (nf f) (S1 H) / (liftC * (petOne (nf f) : ℂ))

omit hne huniv in
theorem coord_mul (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) (H : PosPlusCuspForm (2 * 6)) :
    coord f H * liftC = CuspForm.peterssonInnerFd (nf f) (S1 H) / (petOne (nf f) : ℂ) := by
  have hp : (petOne (nf f) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (petOne_newformBasis_pos f).ne'
  unfold coord
  field_simp [liftC_ne_zero]

/-- **The Kohnen forms are a basis of `S⁺_{25/2}`**, with coordinates read through the lift. -/
theorem posPlus_eq_sum_two (H : PosPlusCuspForm (2 * 6)) :
    H = coord f₁ H • kohnenForm f₁ + coord f₂ H • kohnenForm f₂ := by
  apply S1_injective
  rw [map_add, map_smul, map_smul, S1_kohnenForm, S1_kohnenForm, smul_smul, smul_smul,
    coord_mul, coord_mul]
  exact cuspForm_eq_sum_two hne huniv (S1 H)

end TwoForms

/-! ## The Poincaré series at the frequencies `1` and `4` -/

/-- The `n`-th Poincaré series of `S⁺_{25/2}`. -/
noncomputable def poin (n : ℕ) (hn : 0 < n) (hmod : n % 4 = 0 ∨ n % 4 = 1) :
    PosPlusCuspForm (2 * 6) :=
  poincarePos (2 * 6) (by norm_num) (even_two_mul 6) n hn hmod

/-- The constant `b₁(f) = 2⁻¹² (11!/π¹²) L(f, 12)` of the first coefficient of the adjoint. -/
noncomputable def b1 (f : CuspForm 𝒮ℒ ((2 * (2 * 6) : ℕ) : ℤ)) : ℂ :=
  bAdjPos 6 (by norm_num) 1 Int.isFundamentalDiscr_one zero_lt_one f

theorem pairing_poin_one (f : CuspForm 𝒮ℒ ((2 * (2 * 6) : ℕ) : ℤ)) :
    CuspForm.peterssonInnerFd f (S1 (poin 1 one_pos (Or.inr rfl))) =
      2 * conj (b1 f) * (kappaPos (2 * 6) 1 : ℂ) :=
  peterssonInnerFd_shkCusp_poincarePos (j := 6) (by norm_num) Int.isFundamentalDiscr_one
    zero_lt_one f

/-- **The analytic input**: the fourth Fourier coefficient of the adjoint lift `Φ₁*` of a
`T₂`-eigenform is `(a − 2^{2j−1})` times its first.  This is a statement about Shintani's
integrals over the quadratic forms of discriminant `4`. -/
def AdjointFourierFour (j : ℕ) (hj : 1 ≤ j) : Prop :=
  ∀ (f : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ)) (a : ℂ),
    heckeTCuspLevelOne ((2 * (2 * j) : ℕ) : ℤ) 2 f = a • f →
    ∀ (v : ℝ) (hv : 0 < v),
      ∫ u in Set.Ioo (0 : ℝ) 1,
          (kdDPos 1 Int.isFundamentalDiscr_one zero_lt_one).adjMuPos (2 * j) 0 f
            (⟨(u : ℂ) + (v : ℂ) * I, by simpa using hv⟩ : ℍ) *
            cexp (-(2 * π * I * (u : ℂ))) =
        (a - 2 ^ (2 * j - 1)) *
          bAdjPos j hj 1 Int.isFundamentalDiscr_one zero_lt_one f * Real.exp (-(2 * π * v))

/-- **Poincaré pairing with the adjoint at a general frequency**: a Fourier coefficient of the
adjoint lift at the frequency `n` gives its pairing with the `n`-th Poincaré series. -/
theorem integral_fdo_poincarePos_adjPos_of_fourier {j : ℕ} (hj : 2 ≤ j) (T : KDatumPos) {n : ℕ}
    (hn : 0 < n) (hmod : n % 4 = 0 ∨ n % 4 = 1)
    (f : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ)) (b : ℂ)
    (hF : ∀ (v : ℝ) (hv : 0 < v),
      ∫ u in Set.Ioo (0 : ℝ) 1,
          T.adjMuPos (2 * j) (((n : ZMod 2).val : ℕ) : ℤ) f
            (⟨(u : ℂ) + (v : ℂ) * I, by simpa using hv⟩ : ℍ) *
            cexp (-(2 * π * I * ((n : ℂ) * u / 4))) =
        b * Real.exp (-(π * (n : ℝ) * v / 2))) :
    ∫ τ in ModularGroup.fdo,
        (poincarePos (2 * j) (by omega) (even_two_mul j) n hn hmod 0 τ *
            conj (T.adjMuPos (2 * j) 0 f τ) +
          poincarePos (2 * j) (by omega) (even_two_mul j) n hn hmod 1 τ *
            conj (T.adjMuPos (2 * j) 1 f τ)) *
          ((τ.im ^ (((2 * j : ℕ) : ℝ) + 1 / 2) : ℝ) : ℂ) =
      2 * conj b * (kappaPos (2 * j) n : ℂ) := by
  have hk : (0 : ℤ) ≤ ((2 * (2 * j) : ℕ) : ℤ) := by positivity
  obtain ⟨C0, hC0, c0, hc0, h0⟩ := T.exists_adjMuPos_decay (2 * j) (by omega) 0 hk f
  obtain ⟨C1, hC1, c1, hc1, h1⟩ := T.exists_adjMuPos_decay (2 * j) (by omega) 1 hk f
  have hv0 : ((0 : ZMod 2).val : ℤ) = 0 := rfl
  have hv1 : ((1 : ZMod 2).val : ℤ) = 1 := rfl
  let Y : ZMod 2 → ℍ → ℂ := fun μ τ ↦ T.adjMuPos (2 * j) (μ.val : ℤ) f (τ : ℂ)
  have hM : ∀ g : Mp2Z, mslash (2 * (2 * j) + 1) (posRep 1) g (fun τ μ ↦ Y μ τ) =
      fun τ μ ↦ Y μ τ := fun g ↦ adjPosPair_mslash T hk f g
  have hC : ∀ μ : ZMod 2, Continuous (Y μ) := fun μ ↦ T.continuous_adjMuPos (2 * j) hk f _
  have hdecay : ∀ (μ : ZMod 2) (τ : ℍ), 1 / 2 ≤ τ.im →
      ‖Y μ τ‖ ≤ (C0 + C1) * τ.im ^ (0 : ℝ) * Real.exp (-(min c0 c1 * τ.im)) := by
    intro μ τ hτ
    rw [Real.rpow_zero, mul_one]
    have e0 : Real.exp (-(c0 * τ.im)) ≤ Real.exp (-(min c0 c1 * τ.im)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left c0 c1, τ.im_pos])
    have e1 : Real.exp (-(c1 * τ.im)) ≤ Real.exp (-(min c0 c1 * τ.im)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right c0 c1, τ.im_pos])
    have x0 := Real.exp_pos (-(min c0 c1 * τ.im))
    have hμ : μ = 0 ∨ μ = 1 := by
      have hall : ∀ ν : ZMod 2, ν = 0 ∨ ν = 1 := by decide
      exact hall μ
    rcases hμ with rfl | rfl
    · have := h0 τ hτ
      change ‖T.adjMuPos (2 * j) (((0 : ZMod 2).val : ℕ) : ℤ) f τ‖ ≤ _
      rw [hv0]
      nlinarith [mul_le_mul_of_nonneg_left e0 hC0.le]
    · have := h1 τ hτ
      change ‖T.adjMuPos (2 * j) (((1 : ZMod 2).val : ℕ) : ℤ) f τ‖ ≤ _
      rw [hv1]
      nlinarith [mul_le_mul_of_nonneg_left e1 hC1.le]
  have hmin : 0 < min c0 c1 := lt_min hc0 hc1
  have key := integral_fdo_poincarePos_pair_Ioo (lam := 2 * j) (by omega) (even_two_mul j)
    (D := n) hn hmod
    (PosPlusPair.ofMslashAndDecay (C := C0 + C1) (c := min c0 c1) (a := 0) (y₀ := 1 / 2) Y hM hC
      hmin hdecay) b hF
  have e0 : ∀ τ : ℍ, Y 0 τ = T.adjMuPos (2 * j) 0 f τ := fun τ ↦
    congrArg (fun m : ℤ ↦ T.adjMuPos (2 * j) m f (τ : ℂ)) hv0
  have e1 : ∀ τ : ℍ, Y 1 τ = T.adjMuPos (2 * j) 1 f τ := fun τ ↦
    congrArg (fun m : ℤ ↦ T.adjMuPos (2 * j) m f (τ : ℂ)) hv1
  simp only [PosPlusPair.ofMslashAndDecay, PosPlusPair.ofMslashOfIsBigO, e0, e1] at key
  exact key

/-- The pairing of an eigenform with the lift of the fourth Poincaré series. -/
theorem pairing_poin_four (h4 : AdjointFourierFour 6 (by norm_num))
    (f : CuspForm 𝒮ℒ ((2 * (2 * 6) : ℕ) : ℤ)) (a : ℂ)
    (hf : heckeTCuspLevelOne ((2 * (2 * 6) : ℕ) : ℤ) 2 f = a • f) :
    CuspForm.peterssonInnerFd f (S1 (poin 4 (by norm_num) (Or.inl rfl))) =
      2 * conj ((a - 2 ^ 11) * b1 f) * (kappaPos (2 * 6) 4 : ℂ) := by
  have hF : ∀ (v : ℝ) (hv : 0 < v),
      ∫ u in Set.Ioo (0 : ℝ) 1,
          (kdDPos 1 Int.isFundamentalDiscr_one zero_lt_one).adjMuPos (2 * 6)
            ((((4 : ℕ) : ZMod 2).val : ℕ) : ℤ) f
            (⟨(u : ℂ) + (v : ℂ) * I, by simpa using hv⟩ : ℍ) *
            cexp (-(2 * π * I * (((4 : ℕ) : ℂ) * u / 4))) =
        ((a - 2 ^ 11) * b1 f) * Real.exp (-(π * ((4 : ℕ) : ℝ) * v / 2)) := by
    intro v hv
    have h := h4 f a hf v hv
    have hval : ((((4 : ℕ) : ZMod 2).val : ℕ) : ℤ) = 0 := by decide
    rw [hval]
    have hl : (fun u : ℝ ↦
          (kdDPos 1 Int.isFundamentalDiscr_one zero_lt_one).adjMuPos (2 * 6) 0 f
            (⟨(u : ℂ) + (v : ℂ) * I, by simpa using hv⟩ : ℍ) *
            cexp (-(2 * π * I * (((4 : ℕ) : ℂ) * u / 4)))) =
        fun u : ℝ ↦
          (kdDPos 1 Int.isFundamentalDiscr_one zero_lt_one).adjMuPos (2 * 6) 0 f
            (⟨(u : ℂ) + (v : ℂ) * I, by simpa using hv⟩ : ℍ) *
            cexp (-(2 * π * I * (u : ℂ))) := by
      funext u
      congr 2
      push_cast
      ring
    rw [hl, h]
    unfold b1
    congr 2
    push_cast
    ring_nf
  have key := integral_fdo_poincarePos_adjPos_of_fourier (j := 6) (by norm_num)
    (kdDPos 1 Int.isFundamentalDiscr_one zero_lt_one) (n := 4) (by norm_num) (Or.inl rfl) f
    ((a - 2 ^ 11) * b1 f) hF
  rw [← key]
  exact peterssonInnerFd_shkCuspPosAllD Int.isFundamentalDiscr_one zero_lt_one
    (poin 4 (by norm_num) (Or.inl rfl)) (by norm_num) (even_two_mul 6) f

/-! ## Orthogonality of the two Kohnen forms -/

section Orthogonality

variable {f₁ f₂ : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)} (hne : f₁ ≠ f₂)
  (huniv : (Finset.univ : Finset (Newform 1 ((2 * (2 * 6) : ℕ) : ℤ))) = {f₁, f₂})

/-- The normalised coordinate `B_f = 2 conj(b₁(f))/(C ⟨f, f⟩)` of the first Poincaré series. -/
noncomputable def bB (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) : ℂ :=
  2 * conj (b1 (nf f)) / (liftC * (petOne (nf f) : ℂ))

theorem coord_poin_one (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    coord f (poin 1 one_pos (Or.inr rfl)) = bB f * (kappaPos (2 * 6) 1 : ℂ) := by
  unfold coord bB
  rw [pairing_poin_one]
  ring

theorem coord_poin_four (h4 : AdjointFourierFour 6 (by norm_num))
    (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    coord f (poin 4 (by norm_num) (Or.inl rfl)) =
      (a2 f - 2 ^ 11) * bB f * (kappaPos (2 * 6) 4 : ℂ) := by
  unfold coord bB
  rw [pairing_poin_four h4 (nf f) (a2 f) (heckeT_two_nf f), map_mul, map_sub, conj_a2]
  simp only [map_pow, map_ofNat]
  ring

include hne huniv in
/-- The reproducing property at the frequency `n`, written in the Kohnen basis. -/
theorem gram_relation {n : ℕ} (hn : 0 < n) (hmod : n % 4 = 0 ∨ n % 4 = 1)
    (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    coord f₁ (poin n hn hmod) * plusInnerPos (kohnenForm f₁) (kohnenForm f) +
        coord f₂ (poin n hn hmod) * plusInnerPos (kohnenForm f₂) (kohnenForm f) =
      2 * conj ((kohnenForm f).coeff n) * (kappaPos (2 * 6) n : ℂ) := by
  have hrep : plusInnerPos (poin n hn hmod) (kohnenForm f) =
      2 * conj ((kohnenForm f).coeff n) * (kappaPos (2 * 6) n : ℂ) :=
    plusInnerPos_poincarePos (by norm_num) (even_two_mul 6) hn hmod (kohnenForm f)
  rw [← hrep]
  conv_rhs => rw [posPlus_eq_sum_two hne huniv (poin n hn hmod)]
  rw [plusInnerPos_add_left, plusInnerPos_smul_left, plusInnerPos_smul_left]

include hne huniv in
/-- **Orthogonality of the two Kohnen forms of weight `25/2`**, from the fourth Fourier
coefficient of the adjoint lift. -/
theorem plusInnerPos_kohnenForm_of_ne (h4 : AdjointFourierFour 6 (by norm_num)) :
    plusInnerPos (kohnenForm f₁) (kohnenForm f₂) = 0 := by
  have hk1 : (kappaPos (2 * 6) 1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kappaPos_pos (by norm_num) one_pos).ne'
  have hk4 : (kappaPos (2 * 6) 4 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kappaPos_pos (by norm_num) (by norm_num)).ne'
  set G11 := plusInnerPos (kohnenForm f₁) (kohnenForm f₁) with hG11
  set G12 := plusInnerPos (kohnenForm f₁) (kohnenForm f₂) with hG12
  set G21 := plusInnerPos (kohnenForm f₂) (kohnenForm f₁) with hG21
  set G22 := plusInnerPos (kohnenForm f₂) (kohnenForm f₂) with hG22
  set ρ₁ := a2 f₁ - 2 ^ 11 with hρ₁
  set ρ₂ := a2 f₂ - 2 ^ 11 with hρ₂
  have hρ : ρ₁ ≠ ρ₂ := fun h ↦ hne (coeff_two_injective (by
    have := congrArg (fun z : ℂ ↦ z + 2 ^ 11) h
    simpa [hρ₁, hρ₂] using this))
  have hcρ₁ : conj ρ₁ = ρ₁ := by
    rw [hρ₁, map_sub, conj_a2]; simp only [map_pow, map_ofNat]
  have hcρ₂ : conj ρ₂ = ρ₂ := by
    rw [hρ₂, map_sub, conj_a2]; simp only [map_pow, map_ofNat]
  -- the four relations
  have r11 := gram_relation hne huniv one_pos (Or.inr rfl) f₁
  have r12 := gram_relation hne huniv one_pos (Or.inr rfl) f₂
  have r41 := gram_relation hne huniv (n := 4) (by norm_num) (Or.inl rfl) f₁
  have r42 := gram_relation hne huniv (n := 4) (by norm_num) (Or.inl rfl) f₂
  rw [coord_poin_one, coord_poin_one, kohnenForm_coeff_one, map_one] at r11 r12
  rw [coord_poin_four h4, coord_poin_four h4, kohnenForm_coeff_four] at r41 r42
  rw [← hρ₁, ← hρ₂] at r41 r42
  rw [hcρ₁] at r41
  rw [hcρ₂] at r42
  have e11 : bB f₁ * G11 + bB f₂ * G21 = 2 := by
    apply mul_right_cancel₀ hk1
    linear_combination r11
  have e12 : bB f₁ * G12 + bB f₂ * G22 = 2 := by
    apply mul_right_cancel₀ hk1
    linear_combination r12
  have e41 : ρ₁ * bB f₁ * G11 + ρ₂ * bB f₂ * G21 = 2 * ρ₁ := by
    apply mul_right_cancel₀ hk4
    linear_combination r41
  have e42 : ρ₁ * bB f₁ * G12 + ρ₂ * bB f₂ * G22 = 2 * ρ₂ := by
    apply mul_right_cancel₀ hk4
    linear_combination r42
  have hsub : ρ₁ - ρ₂ ≠ 0 := sub_ne_zero.mpr hρ
  have z21 : bB f₂ * G21 = 0 := by
    have : (ρ₁ - ρ₂) * (bB f₂ * G21) = 0 := by linear_combination ρ₁ * e11 - e41
    exact (mul_eq_zero.mp this).resolve_left hsub
  have z12 : bB f₁ * G12 = 0 := by
    have : (ρ₁ - ρ₂) * (bB f₁ * G12) = 0 := by linear_combination e42 - ρ₂ * e12
    exact (mul_eq_zero.mp this).resolve_left hsub
  by_contra hG
  have hG21 : G21 ≠ 0 := by
    intro h
    apply hG
    have hc := plusInnerPos_conj_symm (kohnenForm f₂) (kohnenForm f₁)
    rw [← hG21, ← hG12, h, map_zero] at hc
    exact hc.symm
  have hb1 : bB f₁ = 0 := (mul_eq_zero.mp z12).resolve_right hG
  have hb2 : bB f₂ = 0 := (mul_eq_zero.mp z21).resolve_right hG21
  rw [hb1, hb2] at e11
  norm_num at e11

end Orthogonality

/-! ## The Kohnen–Zagier formula for the two eigenforms of weight `24` -/

/-- Orthogonality for any two distinct eigenforms of weight `24`. -/
theorem plusInnerPos_kohnenForm_eq_zero (h4 : AdjointFourierFour 6 (by norm_num))
    {f f' : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)} (h : f ≠ f') :
    plusInnerPos (kohnenForm f) (kohnenForm f') = 0 := by
  obtain ⟨f₁, f₂, hne, huniv⟩ := exists_two_newforms
  have hmem : ∀ x : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ), x = f₁ ∨ x = f₂ := fun x ↦ by
    have hx := Finset.mem_univ x
    rw [huniv, Finset.mem_insert, Finset.mem_singleton] at hx
    exact hx
  have h12 := plusInnerPos_kohnenForm_of_ne hne huniv h4
  have h21 : plusInnerPos (kohnenForm f₂) (kohnenForm f₁) = 0 := by
    rw [← plusInnerPos_conj_symm, h12, map_zero]
  rcases hmem f with rfl | rfl <;> rcases hmem f' with rfl | rfl
  · exact absurd rfl h
  · exact h12
  · exact h21
  · exact absurd rfl h

/-- **The individual Kohnen–Zagier formula at weight `24`, in a space of dimension two.**  Let
`f` be either of the two normalised eigenforms of weight `24` and `g` its Kohnen form.  For a
fundamental discriminant `D > 0` at which the Kohnen forms satisfy Kohnen's relation
`c(4D) + χ_D(2) 2¹¹ c(D) = a(2) c(D)`,
`|c_g(D)|²/⟨g, g⟩ = (11!/π¹²) D^{23/2} L(f ⊗ χ_D, 12)/⟨f, f⟩`. -/
theorem kohnenZagier_weight24 (h4 : AdjointFourierFour 6 (by norm_num)) {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (hK : ∀ f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ),
      shkLinPos hD hDpos (by norm_num) (even_two_mul 6) (kohnenForm f) =
        (liftCDPos D.natAbs (2 * 6) * (kohnenForm f).coeff D.natAbs) • nf f)
    (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    ((‖(kohnenForm f).coeff D.natAbs‖ : ℂ) ^ 2) / (plusPetPosNorm (kohnenForm f) : ℂ) =
      (((2 * 6 - 1).factorial : ℂ) / (π : ℂ) ^ (2 * 6)) *
        (((D.natAbs : ℝ) ^ (((2 * 6 : ℕ) : ℝ) - 1 / 2) : ℝ) : ℂ) *
        ModularForm.L (by norm_num : (0 : ℤ) < ((2 * (2 * 6) : ℕ) : ℤ))
          (twistOne (chiD hD) (nf f)) ((2 * 6 : ℕ) : ℂ) / (petOne (nf f) : ℂ) := by
  obtain ⟨f₁, f₂, hne, huniv⟩ := exists_two_newforms
  have hmem : ∀ x : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ), x = f₁ ∨ x = f₂ := fun x ↦ by
    have hx := Finset.mem_univ x
    rw [huniv, Finset.mem_insert, Finset.mem_singleton] at hx
    exact hx
  have hzero : ∀ F : CuspForm 𝒮ℒ ((2 * (2 * 6) : ℕ) : ℤ),
      CuspForm.peterssonInnerFd F (0 : CuspForm 𝒮ℒ ((2 * (2 * 6) : ℕ) : ℤ)) = 0 := fun F ↦ by
    have h' := CuspForm.peterssonInnerFd_smul_right (0 : ℂ) F 0
    rwa [zero_smul, zero_mul] at h'
  -- the complement of `g_f` is spanned by the other Kohnen form
  have hperp : ∀ {f f' : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)}, f ≠ f' →
      ∀ W : PosPlusCuspForm (2 * 6), W = coord f W • kohnenForm f + coord f' W • kohnenForm f' →
      plusInnerPos W (kohnenForm f) = 0 →
      CuspForm.peterssonInnerFd (nf f)
        (shkLinPos hD hDpos (by norm_num) (even_two_mul 6) W) = 0 := by
    intro f f' hff W hW hWg
    have hg : (plusPetPos (kohnenForm f) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (plusPetPos_pos_of_ne_zero (kohnenForm_ne_zero f)).ne'
    have h0 : coord f W = 0 := by
      have h := hWg
      rw [hW, plusInnerPos_add_left, plusInnerPos_smul_left, plusInnerPos_smul_left,
        plusInnerPos_kohnenForm_eq_zero h4 hff.symm, mul_zero, add_zero, plusInnerPos_self] at h
      exact (mul_eq_zero.mp h).resolve_right hg
    rw [hW, h0, zero_smul, zero_add, map_smul, hK f', CuspForm.peterssonInnerFd_smul_right,
      CuspForm.peterssonInnerFd_smul_right, peterssonInnerFd_newformBasis_of_ne hff, mul_zero,
      mul_zero]
  refine kohnenZagierPos_of_orthogonal_splitting (j := 6) (by norm_num) hD hDpos (kohnenForm f)
    (kohnenForm_ne_zero f) (nf f) (newformBasis_ne_zero f) (im_coeff_newformBasis f) (hK f) ?_
  intro W hWg
  rcases hmem f with rfl | rfl
  · exact hperp hne W (posPlus_eq_sum_two hne huniv W) hWg
  · refine hperp hne.symm W ?_ hWg
    rw [add_comm]
    exact posPlus_eq_sum_two hne huniv W

/-- **Kohnen's relation gives the lift.**  If the Kohnen form `g` of `f` satisfies
`c_g(4D) + χ_D(2) 2¹¹ c_g(D) = a_f(2) c_g(D)`, then `Φ_D(g) = C_D c_g(D) f`: both sides have the
same first two coefficients, and two coefficients decide in `S₂₄`. -/
theorem shkLinPos_kohnenForm_of_relation {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ))
    (hrel : (kohnenForm f).coeff (D.natAbs * 2 ^ 2) +
        ((fundamentalDiscriminantChar D hD (2 : ZMod D.natAbs) : ℤ) : ℂ) * 2 ^ 11 *
          (kohnenForm f).coeff D.natAbs =
      a2 f * (kohnenForm f).coeff D.natAbs) :
    shkLinPos hD hDpos (by norm_num) (even_two_mul 6) (kohnenForm f) =
      (liftCDPos D.natAbs (2 * 6) * (kohnenForm f).coeff D.natAbs) • nf f := by
  refine eq_of_coeff_one_two ?_ ?_
  · have h := coeff_shkLinPos hD hDpos (lam := 2 * 6) (by norm_num) (even_two_mul 6)
      (kohnenForm f) 1
    rw [Nat.cast_one, liftCoeffPos_one] at h
    rw [h, ← coeffₗ_apply, map_smul, coeffₗ_apply, coeff_one_newformBasis, smul_eq_mul, mul_one]
  · have h : (qExpansion 1 (shkLinPos hD hDpos (lam := 2 * 6) (by norm_num) (even_two_mul 6)
          (kohnenForm f))).coeff 2 = liftCoeffPos D hD (kohnenForm f) ((2 : ℕ) : ℤ) :=
      coeff_shkLinPos hD hDpos (lam := 2 * 6) (by norm_num) (even_two_mul 6) (kohnenForm f) 2
    have hda : (2 : ℕ).divisorsAntidiagonal = {(1, 2), (2, 1)} := by decide
    have hpos : (0 : ℤ) < ((2 : ℕ) : ℤ) := by norm_num
    rw [h, liftCoeffPos]
    simp only [hpos, ↓reduceIte]
    rw [show (((2 : ℕ) : ℤ)).toNat = 2 from rfl, hda, Finset.sum_pair (by decide),
      ← coeffₗ_apply, map_smul, coeffₗ_apply, smul_eq_mul]
    simp only [Nat.cast_one, map_one, Int.cast_one, one_pow, one_mul, mul_one, Nat.cast_ofNat]
    have ha : (qExpansion 1 (nf f)).coeff 2 = a2 f := rfl
    rw [ha]
    linear_combination liftCDPos D.natAbs (2 * 6) * hrel

/-- Kohnen's relation holds at `D = 1` by the construction of the Kohnen forms. -/
theorem shkLinPos_one_kohnenForm (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    shkLinPos Int.isFundamentalDiscr_one zero_lt_one (by norm_num) (even_two_mul 6)
        (kohnenForm f) =
      (liftCDPos (1 : ℤ).natAbs (2 * 6) * (kohnenForm f).coeff (1 : ℤ).natAbs) • nf f := by
  have h := S1_kohnenForm f
  have h1 : (kohnenForm f).coeff (1 : ℤ).natAbs = 1 := kohnenForm_coeff_one f
  rw [h1, mul_one]
  exact h

/-- **Kohnen–Zagier at `D = 1` for the two eigenforms of weight `24`**:
`1/⟨g, g⟩ = (11!/π¹²) L(f, 12)/⟨f, f⟩`, with `g` the Kohnen form of `f` normalised by `c(1) = 1`
and `⟨g, g⟩` the `Γ₀(4)` Petersson norm. -/
theorem kohnenZagier_weight24_one (h4 : AdjointFourierFour 6 (by norm_num))
    (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    (1 : ℂ) / (plusPetPosNorm (kohnenForm f) : ℂ) =
      (((2 * 6 - 1).factorial : ℂ) / (π : ℂ) ^ (2 * 6)) *
        ModularForm.L (by norm_num : (0 : ℤ) < ((2 * (2 * 6) : ℕ) : ℤ)) (nf f)
          ((2 * 6 : ℕ) : ℂ) / (petOne (nf f) : ℂ) := by
  have h := kohnenZagier_weight24 h4 Int.isFundamentalDiscr_one zero_lt_one
    shkLinPos_one_kohnenForm f
  have h1 : (kohnenForm f).coeff (1 : ℤ).natAbs = 1 := kohnenForm_coeff_one f
  have hr : (((1 : ℤ).natAbs : ℝ) ^ (((2 * 6 : ℕ) : ℝ) - 1 / 2) : ℝ) = 1 := by
    rw [show (((1 : ℤ).natAbs : ℕ) : ℝ) = 1 by norm_num, Real.one_rpow]
  rw [h1, hr, L_twistOne_chiD_one] at h
  simpa using h

/-- **Positivity of the central value** `L(f, 12)` for both eigenforms of weight `24`. -/
theorem L_weight24_central_pos (h4 : AdjointFourierFour 6 (by norm_num))
    (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    0 < (ModularForm.L (by norm_num : (0 : ℤ) < ((2 * (2 * 6) : ℕ) : ℤ)) (nf f)
      ((2 * 6 : ℕ) : ℂ)).re := by
  have h := kohnenZagier_weight24_one h4 f
  have hg : 0 < plusPetPosNorm (kohnenForm f) :=
    plusPetPosNorm_pos_of_ne_zero (kohnenForm_ne_zero f)
  have hf : 0 < petOne (nf f) := petOne_newformBasis_pos f
  set L := ModularForm.L (by norm_num : (0 : ℤ) < ((2 * (2 * 6) : ℕ) : ℤ)) (nf f)
    ((2 * 6 : ℕ) : ℂ) with hL
  have hLeq : L = ((petOne (nf f) / plusPetPosNorm (kohnenForm f) *
      (π ^ (2 * 6) / ((2 * 6 - 1).factorial : ℝ)) : ℝ) : ℂ) := by
    have hfac : (((2 * 6 - 1).factorial : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_ne_zero _)
    have hpi : (π : ℂ) ^ (2 * 6) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hgC : (plusPetPosNorm (kohnenForm f) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
    have hfC : (petOne (nf f) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf.ne'
    push_cast
    field_simp at h ⊢
    linear_combination -h
  rw [hLeq, Complex.ofReal_re]
  positivity

end TauTrack.ShimuraKohnen.Weight24
