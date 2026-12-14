import TauTrack.ShimuraKohnen.KohnenZagierPosAllD
import TauTrack.Haberland.HeckeSelfAdjoint
import TauCeti.NumberTheory.ModularForms.Newforms.OrthogonalBasis
import TauCeti.NumberTheory.ModularForms.Newforms.Conjugate

/-!
# The averaged Kohnen–Zagier formula in every dimension (`D > 0`, weight `4j`)

For level one, weight `2λ = 4j` (`j ≥ 2`) and a fundamental discriminant `D > 0`, the existing
proof of Kohnen–Zagier's formula uses three analytic identities that hold in every dimension:
the reproducing property of the `D`-th Poincaré series `P_D` of the plus space
(`plusInnerPos_poincarePos`), the adjointness of the `D`-th Shimura lift `Φ_D` and its adjoint
`Φ*_D` (`lift_adjoint_pos`), and the `D`-th Fourier coefficient of `Φ*_D f`
(`integral_fdo_poincarePos_adjPos`). Dimension one enters only when `P_D` and `Φ_D(P_D)` are
written as multiples of a generator. This file removes that step.

* **The pairing form** (`peterssonInnerFd_shkCusp_poincarePos`): for every cusp form `f` of
  weight `4j`, `⟨f, Φ_D(P_D)⟩ = 2 κ · conj(b_D(f))`, where `b_D(f)` is the explicit multiple
  `(−1)^j (D/2)^{2j} ((2j−1)!/π^{2j}) L(f ⊗ χ_D, 2j)` of the central value. So `Φ_D(P_D)` is the
  Petersson dual of the functional `f ↦ L(f ⊗ χ_D, 2j)`; no basis is chosen.
* **The Hecke eigenbasis** (Tau Ceti's `levelOneNewformBasis`): the normalised eigenforms of
  level one form a basis of `S_k(SL₂(ℤ))`, are pairwise orthogonal
  (`peterssonInnerFd_newformBasis_of_ne`), have first coefficient `1` and real coefficients.
* **The averaged formula** (`poincarePos_coeff_eq_sum_L`): the `D`-th coefficient of `P_D` is
  `κ · 2^{−4j} ((2j−1)!/π^{2j}) D^{2j−1/2} Σ_f L(f ⊗ χ_D, 2j)/⟨f, f⟩`, the sum over the normalised
  Hecke eigenforms of weight `4j`.
* **The trace identity** (`averaged_kohnenZagier_pos`): for every basis `(H_i)` of the plus space
  that is orthogonal for the Petersson product,
  `Σ_i |c_{H_i}(D)|²/⟨H_i, H_i⟩ = ((2j−1)!/π^{2j}) D^{2j−1/2} Σ_f L(f ⊗ χ_D, 2j)/⟨f, f⟩`.
* **The splitting criterion** (`kohnenZagierPos_of_orthogonal_splitting`): the individual formula
  for a pair `(g, f)` with `Φ_D(g) = C c_g(D) f` holds in any dimension as soon as the plus space
  is `ℂ g ⊕ W` with `W ⊥ g` and `Φ_D(W) ⊥ f`.  In dimension one `W = 0` and the criterion is the
  existing `kohnenZagierPosAllD_of_dim_one` (`kohnenZagierPosAllD_of_dim_one'`).

Sources: Kohnen–Zagier, *Invent. Math.* 64 (1981), Theorem 1 and its Corollary (recalled).
No named inputs.
-/

open Complex Filter Topology Set MeasureTheory ModularForm
open UpperHalfPlane hiding I
open scoped Real ComplexConjugate MatrixGroups ModularForm

namespace TauTrack.ShimuraKohnen.Averaged

open TauCeti HeckeRing.GL2
open TauCeti.Multiquadratic
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.ShimuraKohnen.PosPlusSpace TauTrack.ShimuraKohnen.PoincarePos
open TauTrack.ShimuraKohnen.TwistPosAllD TauTrack.ShimuraKohnen.AdjointPosAllD

/-! ## The level-one Hecke eigenbasis -/

/-- The normalised Hecke eigenforms of level one and weight `k` form a finite set. -/
noncomputable instance newformFintype (k : ℤ) : Fintype (Newform 1 k) := Fintype.ofFinite _

/-- **Distinct normalised eigenforms of level one are orthogonal.** -/
theorem peterssonInnerFd_newformBasis_of_ne {k : ℤ} {f g : Newform 1 k} (h : f ≠ g) :
    CuspForm.peterssonInnerFd (levelOneNewformBasis k f) (levelOneNewformBasis k g) = 0 := by
  have h0 := Newform.peterssonInnerCosets_eq_zero_of_ne h
  have h1 := TauTrack.Haberland.peterssonInnerCosets_gamma1_one
    (levelOneNewformBasis k f) (levelOneNewformBasis k g)
  rw [← cuspFormGamma1OneEquiv_toCuspForm, ← cuspFormGamma1OneEquiv_toCuspForm,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, h0] at h1
  rw [CuspForm.peterssonInnerFd_def, ← cuspFormGamma1OneEquiv_toCuspForm,
    ← cuspFormGamma1OneEquiv_toCuspForm]
  exact h1.symm

theorem coeff_newformBasis {k : ℤ} (f : Newform 1 k) (n : ℕ) :
    (qExpansion 1 (levelOneNewformBasis k f)).coeff n = (qExpansion 1 f.toCuspForm).coeff n := by
  rw [coe_levelOneNewformBasis_apply]

/-- The first coefficient of a normalised eigenform is `1`. -/
theorem coeff_one_newformBasis {k : ℤ} (f : Newform 1 k) :
    (qExpansion 1 (levelOneNewformBasis k f)).coeff 1 = 1 := by
  rw [coeff_newformBasis]
  exact f.isNorm

/-- **The Fourier coefficients of a level-one normalised eigenform are real.** -/
theorem im_coeff_newformBasis {k : ℤ} (f : Newform 1 k) (n : ℕ) :
    ((qExpansion 1 (levelOneNewformBasis k f)).coeff n).im = 0 := by
  have hχ : f.χ = 1 := by
    ext x
    rw [Subsingleton.elim x 1, map_one, map_one]
  have h := Newform.qExpansion_coeff_conj f n
  rw [Newform.conj_eq_self_of_χ_eq_one f hχ] at h
  rw [coeff_newformBasis]
  exact Complex.conj_eq_iff_im.mp h.symm

theorem newformBasis_ne_zero {k : ℤ} (f : Newform 1 k) : levelOneNewformBasis k f ≠ 0 :=
  (levelOneNewformBasis k).ne_zero f

theorem petOne_newformBasis_pos {k : ℤ} (f : Newform 1 k) :
    0 < petOne (levelOneNewformBasis k f) :=
  petOne_pos (newformBasis_ne_zero f)

/-- The first-coefficient functional on `S_k(SL₂(ℤ))`. -/
noncomputable def coeffOneₗ (k : ℤ) : CuspForm 𝒮ℒ k →ₗ[ℂ] ℂ where
  toFun g := (qExpansion 1 g).coeff 1
  map_add' g₁ g₂ := by
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL g₁ g₂,
      map_add]
  map_smul' c g := by
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c g,
      map_smul, RingHom.id_apply]

/-- The Petersson pairing against a fixed form, as a linear functional of the second slot. -/
noncomputable def petRightₗ {k : ℤ} (f : CuspForm 𝒮ℒ k) : CuspForm 𝒮ℒ k →ₗ[ℂ] ℂ where
  toFun g := CuspForm.peterssonInnerFd f g
  map_add' g₁ g₂ := CuspForm.peterssonInnerFd_add_right f g₁ g₂
  map_smul' c g := by
    rw [CuspForm.peterssonInnerFd_smul_right, RingHom.id_apply, smul_eq_mul]

/-- **Fourier expansion in the eigenbasis**: the coordinate of `g` at the eigenform `f` is
`⟨f, g⟩/⟨f, f⟩`. -/
theorem repr_newformBasis_mul_petOne {k : ℤ} (g : CuspForm 𝒮ℒ k) (f : Newform 1 k) :
    (levelOneNewformBasis k).repr g f * (petOne (levelOneNewformBasis k f) : ℂ) =
      CuspForm.peterssonInnerFd (levelOneNewformBasis k f) g := by
  have key : ((petOne (levelOneNewformBasis k f) : ℂ) •
      ((Finsupp.lapply f : (Newform 1 k →₀ ℂ) →ₗ[ℂ] ℂ) ∘ₗ
        ((levelOneNewformBasis k).repr : CuspForm 𝒮ℒ k →ₗ[ℂ] (Newform 1 k →₀ ℂ)))) =
      petRightₗ (levelOneNewformBasis k f) := by
    refine (levelOneNewformBasis k).ext fun h ↦ ?_
    simp only [LinearMap.smul_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      Module.Basis.repr_self, Finsupp.lapply_apply, smul_eq_mul]
    change _ = CuspForm.peterssonInnerFd _ _
    by_cases hfh : h = f
    · subst hfh
      rw [Finsupp.single_eq_same, mul_one, petOne_eq_peterssonInnerFd]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hfh), mul_zero,
        peterssonInnerFd_newformBasis_of_ne (Ne.symm hfh)]
  have h := congrArg (fun L : CuspForm 𝒮ℒ k →ₗ[ℂ] ℂ ↦ L g) key
  simp only [LinearMap.smul_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    Finsupp.lapply_apply, smul_eq_mul] at h
  rw [mul_comm]
  exact h

/-- The first coefficient of `g` is the sum of its coordinates in the eigenbasis. -/
theorem coeff_one_eq_sum_repr {k : ℤ} (g : CuspForm 𝒮ℒ k) :
    (qExpansion 1 g).coeff 1 = ∑ f : Newform 1 k, (levelOneNewformBasis k).repr g f := by
  have h := congrArg (coeffOneₗ k) ((levelOneNewformBasis k).sum_repr g)
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  change _ = (qExpansion 1 g).coeff 1 at h
  rw [← h]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have h1 : coeffOneₗ k (levelOneNewformBasis k f) = 1 := coeff_one_newformBasis f
  rw [h1, mul_one]

/-- **The trace of a functional given by a Petersson dual.** If `⟨f, g⟩ = ℓ(f)` on the
eigenbasis, the first coefficient of `g` is `Σ_f ℓ(f)/⟨f, f⟩`. -/
theorem coeff_one_eq_sum_petersson {k : ℤ} (g : CuspForm 𝒮ℒ k) :
    (qExpansion 1 g).coeff 1 =
      ∑ f : Newform 1 k, CuspForm.peterssonInnerFd (levelOneNewformBasis k f) g /
        (petOne (levelOneNewformBasis k f) : ℂ) := by
  rw [coeff_one_eq_sum_repr]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hp : (petOne (levelOneNewformBasis k f) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (petOne_newformBasis_pos f).ne'
  rw [eq_div_iff hp, repr_newformBasis_mul_petOne]

/-! ## The pairing form: `⟨f, Φ_D(H)⟩` through the adjoint -/

theorem posPlusCuspForm_decay {lam : ℕ} (H : PosPlusCuspForm lam) :
    ∃ C, 0 ≤ C ∧ ∃ c, 0 < c ∧ ∀ τ : ℍ, 1 / 2 ≤ τ.im →
      ‖H.hMu0 τ‖ ≤ C * Real.exp (-(c * τ.im)) ∧ ‖H.hMu1 τ‖ ≤ C * Real.exp (-(c * τ.im)) := by
  obtain ⟨C, hC0, hC⟩ := H.exists_norm_comp_le_exp (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨C, hC0, π / 2, by positivity, fun τ hτ ↦ ⟨?_, ?_⟩⟩
  · simpa [PosPlusCuspForm.hMu0_coe] using hC (τ : ℂ) (by simpa using hτ) 0
  · simpa [PosPlusCuspForm.hMu1_coe] using hC (τ : ℂ) (by simpa using hτ) 1

/-- **Adjointness for the lift as a cusp form**: for `H` in the plus space and `f` of weight
`2λ`, `⟨f, Φ_D(H)⟩ = ∫_{𝒟} (H₀ conj(Φ*_D f)₀ + H₁ conj(Φ*_D f)₁) v^{λ+1/2} dμ`. -/
theorem peterssonInnerFd_shkCuspPosAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (H : PosPlusCuspForm lam) (hlam : 2 ≤ lam) (he : Even lam)
    (f : CuspForm 𝒮ℒ ((2 * lam : ℕ) : ℤ)) :
    CuspForm.peterssonInnerFd f (shkCuspPosAllD hD hDpos H hlam he) =
      ∫ τ in ModularGroup.fdo,
        (H.hMu0 τ * conj ((kdDPos D hD hDpos).adjMuPos lam 0 f τ) +
          H.hMu1 τ * conj ((kdDPos D hD hDpos).adjMuPos lam 1 f τ)) *
          ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) := by
  have hadj := (kdDPos D hD hDpos).lift_adjoint_pos (lam := lam)
    (show Continuous fun τ : ℍ ↦ H.hMu0 τ from H.continuous_comp 0)
    (show Continuous fun τ : ℍ ↦ H.hMu1 τ from H.continuous_comp 1)
    (posPlusCuspForm_decay H)
    (by positivity : (0 : ℤ) ≤ ((2 * lam : ℕ) : ℤ)) f
  rw [← hadj, CuspForm.peterssonInnerFd_def, UpperHalfPlane.peterssonInner_fd_eq_fdo,
    UpperHalfPlane.peterssonInner_def]
  refine setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun z _ ↦ ?_
  rw [UpperHalfPlane.petersson, shkCuspPosAllD_apply, zpow_natCast]
  push_cast
  ring

/-- **The pairing form of the averaged formula.** For every cusp form `f` of weight `4j`,
`⟨f, Φ_D(P_D)⟩ = 2 conj(b_D(f)) κ`, with `b_D(f) = (−1)^j (D/2)^{2j} ((2j−1)!/π^{2j})
L(f ⊗ χ_D, 2j)`: the lift of the `D`-th Poincaré series is the Petersson dual of the central
twisted value. -/
theorem peterssonInnerFd_shkCusp_poincarePos {j : ℕ} (hj : 2 ≤ j) {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (f : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ)) :
    CuspForm.peterssonInnerFd f
        (shkCuspPosAllD hD hDpos
          (poincarePos (2 * j) (by omega) (even_two_mul j) D.natAbs (by omega)
            (hmod_of_fund hD hDpos)) (by omega) (even_two_mul j)) =
      2 * conj (bAdjPos j (by omega) D hD hDpos f) * (kappaPos (2 * j) D.natAbs : ℂ) := by
  exact (peterssonInnerFd_shkCuspPosAllD hD hDpos _ _ _ f).trans
    (integral_fdo_poincarePos_adjPos hj hD hDpos f)

/-! ## The averaged formula over the Hecke eigenbasis -/

/-- **The averaged formula, raw constants.** `C_λ c_{P_D}(D) = 2 κ Σ_f conj(b_D(f))/⟨f, f⟩`, the
sum over the normalised Hecke eigenforms of weight `4j`. -/
theorem liftCDPos_mul_poincarePos_coeff {j : ℕ} (hj : 2 ≤ j) {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) :
    liftCDPos D.natAbs (2 * j) *
        (poincarePos (2 * j) (by omega) (even_two_mul j) D.natAbs (by omega)
          (hmod_of_fund hD hDpos)).coeff D.natAbs =
      2 * (kappaPos (2 * j) D.natAbs : ℂ) *
        ∑ f : Newform 1 ((2 * (2 * j) : ℕ) : ℤ),
          conj (bAdjPos j (by omega) D hD hDpos (levelOneNewformBasis _ f)) /
            (petOne (levelOneNewformBasis _ f) : ℂ) := by
  set P := poincarePos (2 * j) (by omega) (even_two_mul j) D.natAbs (by omega)
    (hmod_of_fund hD hDpos) with hP
  have h1 := qExpansion_coeff_shkCuspPosAllD hD hDpos P (by omega) (even_two_mul j) 1
  rw [Nat.cast_one, liftCoeffPos_one] at h1
  rw [← h1, coeff_one_eq_sum_petersson, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [peterssonInnerFd_shkCusp_poincarePos hj hD hDpos]
  ring

theorem L_newformBasis_chiD_im_eq_zero {j : ℕ} (hj : 1 ≤ j) {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) [NeZero D.natAbs]
    (f : Newform 1 ((2 * (2 * j) : ℕ) : ℤ)) :
    (ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
      (twistOne (chiD hD) (levelOneNewformBasis _ f)) ((2 * j : ℕ) : ℂ)).im = 0 :=
  L_twistOne_chiD_pos_im_eq_zero hj hD hDpos _ (im_coeff_newformBasis f)

private theorem liftCDPos_even' (t j : ℕ) :
    liftCDPos t (2 * j) = (-1 : ℂ) ^ j * (2 : ℂ) ^ (2 * j + 1) * (Real.sqrt (t : ℝ) : ℂ) := by
  unfold liftCDPos
  rw [pow_mul, mul_pow, I_sq]
  have h : ((2 : ℂ) ^ 2 * (-1 : ℂ)) ^ j = (-1 : ℂ) ^ j * (2 : ℂ) ^ (2 * j) := by
    rw [mul_pow, ← pow_mul, mul_comm]
  rw [h, pow_succ]
  ring

private theorem rpow_sub_half_mul_sqrt' {D : ℤ} (hDpos : 0 < D) (lam : ℕ) :
    (((D.natAbs : ℝ) ^ ((lam : ℝ) - 1 / 2) : ℝ) : ℂ) * (Real.sqrt (D.natAbs : ℝ) : ℂ) =
      (D : ℂ) ^ lam := by
  have ht : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hDpos.ne'
  have hDr : (D.natAbs : ℝ) = (D : ℝ) := by
    have := congrArg (Int.cast : ℤ → ℝ) (natAbs_cast_eq_of_pos hDpos)
    rwa [Int.cast_natCast] at this
  have h : (D.natAbs : ℝ) ^ ((lam : ℝ) - 1 / 2) * Real.sqrt (D.natAbs : ℝ) = (D : ℝ) ^ lam := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht,
      show ((lam : ℝ) - 1 / 2) + 1 / 2 = (lam : ℝ) by ring, Real.rpow_natCast, hDr]
  have hC := congrArg (fun x : ℝ ↦ (x : ℂ)) h
  push_cast at hC
  exact hC

/-- **The averaged Kohnen–Zagier formula, Poincaré form, in every dimension.** For `j ≥ 2` and
every fundamental `D > 0`, the `D`-th coefficient of the `D`-th Poincaré series of
`S⁺_{2j+1/2}` is
`κ_{2j,D} · 2^{−4j} · ((2j−1)!/π^{2j}) · D^{2j−1/2} · Σ_f L(f ⊗ χ_D, 2j)/⟨f, f⟩`,
the sum over the normalised Hecke eigenforms `f` of level one and weight `4j`. -/
theorem poincarePos_coeff_eq_sum_L {j : ℕ} (hj : 2 ≤ j) {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    (poincarePos (2 * j) (by omega) (even_two_mul j) D.natAbs (by omega)
        (hmod_of_fund hD hDpos)).coeff D.natAbs =
      (kappaPos (2 * j) D.natAbs : ℂ) * ((2 : ℂ) ^ (2 * (2 * j)))⁻¹ *
        (((2 * j - 1).factorial : ℂ) / (π : ℂ) ^ (2 * j)) *
        (((D.natAbs : ℝ) ^ (((2 * j : ℕ) : ℝ) - 1 / 2) : ℝ) : ℂ) *
        ∑ f : Newform 1 ((2 * (2 * j) : ℕ) : ℤ),
          ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
            (twistOne (chiD hD) (levelOneNewformBasis _ f)) ((2 * j : ℕ) : ℂ) /
            (petOne (levelOneNewformBasis _ f) : ℂ) := by
  have : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
  have hDnat : 0 < D.natAbs := Int.natAbs_pos.mpr hDpos.ne'
  have hraw := liftCDPos_mul_poincarePos_coeff hj hD hDpos
  set P := poincarePos (2 * j) (by omega) (even_two_mul j) D.natAbs (by omega)
    (hmod_of_fund hD hDpos) with hP
  have hsum : ∑ f : Newform 1 ((2 * (2 * j) : ℕ) : ℤ),
        conj (bAdjPos j (by omega) D hD hDpos (levelOneNewformBasis _ f)) /
          (petOne (levelOneNewformBasis _ f) : ℂ) =
      (-1 : ℂ) ^ j * ((D : ℂ) / 2) ^ (2 * j) *
        (((2 * j - 1).factorial : ℂ) / (π : ℂ) ^ (2 * j)) *
        ∑ f : Newform 1 ((2 * (2 * j) : ℕ) : ℤ),
          ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
            (twistOne (chiD hD) (levelOneNewformBasis _ f)) ((2 * j : ℕ) : ℂ) /
            (petOne (levelOneNewformBasis _ f) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [conj_bAdjPos (by omega) hD hDpos _ (im_coeff_newformBasis f), bAdjPos]
    ring
  rw [hsum, liftCDPos_even'] at hraw
  have hsqD : (Real.sqrt (D.natAbs : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hDnat)).ne'
  have hsign0 : (-1 : ℂ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  have h2 : (2 : ℂ) ^ (2 * j + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hDpow := rpow_sub_half_mul_sqrt' hDpos (2 * j)
  have h2split : (2 : ℂ) ^ (2 * (2 * j)) = (2 : ℂ) ^ (2 * j) * (2 : ℂ) ^ (2 * j) := by
    rw [← pow_add]; congr 1; omega
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hsign0 h2) hsqD)
  rw [hraw, div_pow, h2split, ← hDpow]
  field_simp
  ring

/-! ## The trace identity for an orthogonal basis of the plus space -/

/-- **Expansion of the Poincaré series in an orthogonal basis of the plus space**:
`c_{P_D}(D) = 2 κ Σ_i |c_{H_i}(D)|²/⟨H_i, H_i⟩`. -/
theorem poincarePos_coeff_eq_sum_normSq {lam : ℕ} (hlam : 4 ≤ lam) (heven : Even lam) {n : ℕ}
    (hn : 0 < n) (hmod : n % 4 = 0 ∨ n % 4 = 1)
    {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ (PosPlusCuspForm lam))
    (hB : ∀ i i', i ≠ i' → plusInnerPos (B i) (B i') = 0) :
    (poincarePos lam hlam heven n hn hmod).coeff n =
      2 * (kappaPos lam n : ℂ) *
        ∑ i, ((‖(B i).coeff n‖ : ℂ) ^ 2) / (plusPetPos (B i) : ℂ) := by
  classical
  set P := poincarePos lam hlam heven n hn hmod with hP
  have hpet : ∀ i, (plusPetPos (B i) : ℂ) ≠ 0 := fun i ↦
    Complex.ofReal_ne_zero.mpr (plusPetPos_pos_of_ne_zero (B.ne_zero i)).ne'
  -- the coordinates of `P`
  have hrepr : ∀ i, B.repr P i * (plusPetPos (B i) : ℂ) =
      2 * conj ((B i).coeff n) * (kappaPos lam n : ℂ) := by
    intro i
    have hI := plusInnerPos_poincarePos hlam heven hn hmod (B i)
    have hsum : plusInnerPos P (B i) = ∑ i', B.repr P i' * plusInnerPos (B i') (B i) := by
      have hlin : ∀ (s : Finset ι) (c : ι → ℂ),
          plusInnerPos (∑ i' ∈ s, c i' • B i') (B i) =
            ∑ i' ∈ s, c i' * plusInnerPos (B i') (B i) := by
        intro s c
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          have h0 := plusInnerPos_smul_left (0 : ℂ) (B i) (B i)
          rwa [zero_smul, zero_mul] at h0
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, plusInnerPos_add_left,
            plusInnerPos_smul_left, ih]
      conv_lhs => rw [← B.sum_repr P]
      exact hlin Finset.univ _
    rw [hsum, Finset.sum_eq_single i (fun i' _ hne ↦ by rw [hB i' i hne, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h), plusInnerPos_self] at hI
    exact hI
  -- the coefficient of `P`
  have hcoeff : P.coeff n = ∑ i, B.repr P i * (B i).coeff n := by
    have hlin : ∀ (s : Finset ι) (c : ι → ℂ),
        (∑ i ∈ s, c i • B i).coeff n = ∑ i ∈ s, c i * (B i).coeff n := by
      intro s c
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        rfl
    conv_lhs => rw [← B.sum_repr P]
    exact hlin Finset.univ _
  rw [hcoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hr : B.repr P i = 2 * conj ((B i).coeff n) * (kappaPos lam n : ℂ) /
      (plusPetPos (B i) : ℂ) := by
    rw [eq_div_iff (hpet i)]
    exact hrepr i
  have hnorm : conj ((B i).coeff n) * (B i).coeff n = (‖(B i).coeff n‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hr, ← hnorm]
  field_simp

private theorem four_rpow_neg_half_eq' (lam : ℕ) :
    ((4 : ℝ) ^ (-((lam : ℝ) + 1 / 2)) : ℝ) = ((2 : ℝ) ^ (2 * lam + 1))⁻¹ := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
    show (2 : ℝ) * -((lam : ℝ) + 1 / 2) = -(((2 * lam + 1 : ℕ) : ℝ)) by push_cast; ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast]

theorem plusPetPosNorm_cast {lam : ℕ} (H : PosPlusCuspForm lam) :
    (plusPetPosNorm H : ℂ) = ((2 : ℂ) ^ (2 * lam + 1))⁻¹ * (plusPetPos H : ℂ) := by
  unfold plusPetPosNorm
  rw [four_rpow_neg_half_eq']
  push_cast
  rfl

/-- **The averaged Kohnen–Zagier formula in every dimension (`D > 0`, weight `4j`).**
For every basis `(H_i)` of `S⁺_{2j+1/2}` that is orthogonal for the Petersson product, and every
fundamental discriminant `D > 0`,
`Σ_i |c_{H_i}(D)|²/⟨H_i, H_i⟩ = ((2j−1)!/π^{2j}) D^{2j−1/2} Σ_f L(f ⊗ χ_D, 2j)/⟨f, f⟩`,
where `f` runs over the normalised Hecke eigenforms of level one and weight `4j` and `⟨H, H⟩`
is the `Γ₀(4)` Petersson norm `plusPetPosNorm`. -/
theorem averaged_kohnenZagier_pos {j : ℕ} (hj : 2 ≤ j) {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ (PosPlusCuspForm (2 * j)))
    (hB : ∀ i i', i ≠ i' → plusInnerPos (B i) (B i') = 0) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    ∑ i, ((‖(B i).coeff D.natAbs‖ : ℂ) ^ 2) / (plusPetPosNorm (B i) : ℂ) =
      (((2 * j - 1).factorial : ℂ) / (π : ℂ) ^ (2 * j)) *
        (((D.natAbs : ℝ) ^ (((2 * j : ℕ) : ℝ) - 1 / 2) : ℝ) : ℂ) *
        ∑ f : Newform 1 ((2 * (2 * j) : ℕ) : ℤ),
          ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
            (twistOne (chiD hD) (levelOneNewformBasis _ f)) ((2 * j : ℕ) : ℂ) /
            (petOne (levelOneNewformBasis _ f) : ℂ) := by
  have : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
  have hDnat : 0 < D.natAbs := Int.natAbs_pos.mpr hDpos.ne'
  have h1 := poincarePos_coeff_eq_sum_normSq (lam := 2 * j) (by omega) (even_two_mul j) hDnat
    (hmod_of_fund hD hDpos) B hB
  have h2 := poincarePos_coeff_eq_sum_L hj hD hDpos
  rw [h1] at h2
  have hkap : (kappaPos (2 * j) D.natAbs : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kappaPos_pos (by omega) hDnat).ne'
  have h2pow : (2 : ℂ) ^ (2 * (2 * j) + 1) = 2 * (2 : ℂ) ^ (2 * (2 * j)) := by
    rw [pow_succ]; ring
  have h20 : (2 : ℂ) ^ (2 * (2 * j)) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hsum : ∑ i, ((‖(B i).coeff D.natAbs‖ : ℂ) ^ 2) / (plusPetPosNorm (B i) : ℂ) =
      2 * (2 : ℂ) ^ (2 * (2 * j)) *
        ∑ i, ((‖(B i).coeff D.natAbs‖ : ℂ) ^ 2) / (plusPetPos (B i) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [plusPetPosNorm_cast, h2pow]
    have hp : (plusPetPos (B i) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (plusPetPos_pos_of_ne_zero (B.ne_zero i)).ne'
    field_simp
  rw [hsum]
  apply mul_left_cancel₀ hkap
  calc (kappaPos (2 * j) D.natAbs : ℂ) * (2 * (2 : ℂ) ^ (2 * (2 * j)) *
        ∑ i, ((‖(B i).coeff D.natAbs‖ : ℂ) ^ 2) / (plusPetPos (B i) : ℂ))
      = (2 : ℂ) ^ (2 * (2 * j)) * (2 * (kappaPos (2 * j) D.natAbs : ℂ) *
        ∑ i, ((‖(B i).coeff D.natAbs‖ : ℂ) ^ 2) / (plusPetPos (B i) : ℂ)) := by ring
    _ = _ := by
        rw [h2]
        field_simp

/-! ## The lift as a linear map -/

theorem liftCoeffPos_add {D : ℤ} (hD : Int.IsFundamentalDiscr D) {lam : ℕ}
    (F G : PosPlusCuspForm lam) (N : ℤ) :
    liftCoeffPos D hD (F + G) N = liftCoeffPos D hD F N + liftCoeffPos D hD G N := by
  unfold liftCoeffPos
  split_ifs
  · rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [PosPlusCuspForm.add_coeff, mul_add]
  · rw [add_zero]

theorem liftCoeffPos_smul {D : ℤ} (hD : Int.IsFundamentalDiscr D) {lam : ℕ}
    (a : ℂ) (F : PosPlusCuspForm lam) (N : ℤ) :
    liftCoeffPos D hD (a • F) N = a * liftCoeffPos D hD F N := by
  unfold liftCoeffPos
  split_ifs
  · rw [mul_left_comm a, Finset.mul_sum (a := a)]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [PosPlusCuspForm.smul_coeff]
    ring
  · rw [mul_zero]

/-- **The `D`-th Shimura lift as a linear map** `S⁺_{λ+1/2} → S_{2λ}(SL₂(ℤ))`. -/
noncomputable def shkLinPos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (hlam : 2 ≤ lam) (he : Even lam) :
    PosPlusCuspForm lam →ₗ[ℂ] CuspForm 𝒮ℒ ((2 * lam : ℕ) : ℤ) where
  toFun H := shkCuspPosAllD hD hDpos H hlam he
  map_add' F G := by
    refine DFunLike.ext _ _ fun τ ↦ ?_
    change shkCuspPosAllD hD hDpos (F + G) hlam he τ =
      shkCuspPosAllD hD hDpos F hlam he τ + shkCuspPosAllD hD hDpos G hlam he τ
    have h1 := hasSum_qParam_shkCuspPosAllD hD hDpos (F + G) hlam he τ
    have h2 := (hasSum_qParam_shkCuspPosAllD hD hDpos F hlam he τ).add
      (hasSum_qParam_shkCuspPosAllD hD hDpos G hlam he τ)
    have h3 : (fun m : ℕ ↦ liftCoeffPos D hD (F + G) m • Function.Periodic.qParam 1 τ ^ m) =
        fun m : ℕ ↦ liftCoeffPos D hD F m • Function.Periodic.qParam 1 τ ^ m +
          liftCoeffPos D hD G m • Function.Periodic.qParam 1 τ ^ m := by
      funext m
      rw [liftCoeffPos_add, add_smul]
    rw [h3] at h1
    exact h1.unique h2
  map_smul' a F := by
    refine DFunLike.ext _ _ fun τ ↦ ?_
    change shkCuspPosAllD hD hDpos (a • F) hlam he τ = a * shkCuspPosAllD hD hDpos F hlam he τ
    have h1 := hasSum_qParam_shkCuspPosAllD hD hDpos (a • F) hlam he τ
    have h2 := (hasSum_qParam_shkCuspPosAllD hD hDpos F hlam he τ).mul_left a
    have h3 : (fun m : ℕ ↦ liftCoeffPos D hD (a • F) m • Function.Periodic.qParam 1 τ ^ m) =
        fun m : ℕ ↦ a * liftCoeffPos D hD F m • Function.Periodic.qParam 1 τ ^ m := by
      funext m
      rw [liftCoeffPos_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
    rw [h3] at h1
    exact h1.unique h2

@[simp]
theorem shkLinPos_apply {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (hlam : 2 ≤ lam) (he : Even lam) (H : PosPlusCuspForm lam) :
    shkLinPos hD hDpos hlam he H = shkCuspPosAllD hD hDpos H hlam he := rfl

theorem coeff_shkLinPos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (hlam : 2 ≤ lam) (he : Even lam) (H : PosPlusCuspForm lam) (m : ℕ) :
    (qExpansion 1 (shkLinPos hD hDpos hlam he H)).coeff m = liftCoeffPos D hD H m :=
  qExpansion_coeff_shkCuspPosAllD hD hDpos H hlam he m

/-! ## The splitting criterion: the individual formula in any dimension -/

/-- **The individual Kohnen–Zagier formula from an orthogonal splitting.** Let `g` be a nonzero
form of the plus space and `f` a nonzero cusp form of weight `4j` with real coefficients such
that `Φ_D(g) = C_λ c_g(D) f` and such that `Φ_D` maps the orthogonal complement of `g` into the
orthogonal complement of `f`. Then
`|c_g(D)|²/⟨g, g⟩ = ((2j−1)!/π^{2j}) D^{2j−1/2} L(f ⊗ χ_D, 2j)/⟨f, f⟩`, whatever the dimension of
the two spaces. -/
theorem kohnenZagierPos_of_orthogonal_splitting {j : ℕ} (hj : 2 ≤ j) {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (g : PosPlusCuspForm (2 * j)) (hg : g ≠ 0)
    (f : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ)) (hf : f ≠ 0)
    (hfreal : ∀ n : ℕ, ((qExpansion 1 f).coeff n).im = 0)
    (hlift : shkLinPos hD hDpos (by omega) (even_two_mul j) g =
      (liftCDPos D.natAbs (2 * j) * g.coeff D.natAbs) • f)
    (hperp : ∀ W : PosPlusCuspForm (2 * j), plusInnerPos W g = 0 →
      CuspForm.peterssonInnerFd f (shkLinPos hD hDpos (by omega) (even_two_mul j) W) = 0) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    ((‖g.coeff D.natAbs‖ : ℂ) ^ 2) / (plusPetPosNorm g : ℂ) =
      (((2 * j - 1).factorial : ℂ) / (π : ℂ) ^ (2 * j)) *
        (((D.natAbs : ℝ) ^ (((2 * j : ℕ) : ℝ) - 1 / 2) : ℝ) : ℂ) *
        ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
          (twistOne (chiD hD) f) ((2 * j : ℕ) : ℂ) / (petOne f : ℂ) := by
  have : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
  have hDnat : 0 < D.natAbs := Int.natAbs_pos.mpr hDpos.ne'
  set Φ := shkLinPos hD hDpos (by omega : 2 ≤ 2 * j) (even_two_mul j) with hΦ
  set P := poincarePos (2 * j) (by omega) (even_two_mul j) D.natAbs (by omega)
    (hmod_of_fund hD hDpos) with hP
  have hpg : (plusPetPos g : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (plusPetPos_pos_of_ne_zero hg).ne'
  have hpf : (petOne f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (petOne_pos hf).ne'
  have hkap : (kappaPos (2 * j) D.natAbs : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kappaPos_pos (by omega) hDnat).ne'
  -- the component of `P` along `g`
  set x : ℂ := plusInnerPos P g / (plusPetPos g : ℂ) with hx
  set W : PosPlusCuspForm (2 * j) := P - x • g with hW
  have hPW : P = W + x • g := by rw [hW, sub_add_cancel]
  have hWg : plusInnerPos W g = 0 := by
    have h := plusInnerPos_add_left W (x • g) g
    rw [← hPW, plusInnerPos_smul_left, plusInnerPos_self, hx, div_mul_cancel₀ _ hpg] at h
    exact (add_eq_right.mp h.symm)
  have hrep : plusInnerPos P g =
      2 * conj (g.coeff D.natAbs) * (kappaPos (2 * j) D.natAbs : ℂ) :=
    plusInnerPos_poincarePos (by omega) (even_two_mul j) hDnat (hmod_of_fund hD hDpos) g
  -- pair `Φ P` with `f`
  have hpair : CuspForm.peterssonInnerFd f (Φ P) =
      2 * conj (bAdjPos j (by omega) D hD hDpos f) * (kappaPos (2 * j) D.natAbs : ℂ) :=
    peterssonInnerFd_shkCusp_poincarePos hj hD hDpos f
  have hsplit : CuspForm.peterssonInnerFd f (Φ P) =
      x * (liftCDPos D.natAbs (2 * j) * g.coeff D.natAbs) * (petOne f : ℂ) := by
    rw [hPW, map_add, map_smul, CuspForm.peterssonInnerFd_add_right, hperp W hWg, zero_add,
      CuspForm.peterssonInnerFd_smul_right, hlift, CuspForm.peterssonInnerFd_smul_right,
      ← petOne_eq_peterssonInnerFd]
    ring
  rw [hsplit, hx, hrep, conj_bAdjPos (by omega) hD hDpos f hfreal, bAdjPos, liftCDPos_even'] at hpair
  have hnorm : conj (g.coeff D.natAbs) * g.coeff D.natAbs = (‖g.coeff D.natAbs‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hsqD : (Real.sqrt (D.natAbs : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hDnat)).ne'
  have hsign0 : (-1 : ℂ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  have h2 : (2 : ℂ) ^ (2 * j + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h20 : (2 : ℂ) ^ (2 * j) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hDpow := rpow_sub_half_mul_sqrt' hDpos (2 * j)
  have h2split : (2 : ℂ) ^ (2 * (2 * j) + 1) = (2 : ℂ) ^ (2 * j) * (2 : ℂ) ^ (2 * j + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [plusPetPosNorm_cast, h2split, ← hnorm]
  rw [div_pow] at hpair
  have hpair' : conj (g.coeff D.natAbs) * g.coeff D.natAbs * ((-1 : ℂ) ^ j *
      (2 : ℂ) ^ (2 * j + 1) * (Real.sqrt (D.natAbs : ℝ) : ℂ)) * (petOne f : ℂ) =
      (-1 : ℂ) ^ j * ((D : ℂ) ^ (2 * j) / (2 : ℂ) ^ (2 * j)) *
        (((2 * j - 1).factorial : ℂ) / (π : ℂ) ^ (2 * j)) *
        ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
          (twistOne (chiD hD) f) ((2 * j : ℕ) : ℂ) * (plusPetPos g : ℂ) := by
    have h := congrArg (fun t : ℂ ↦ t * (plusPetPos g : ℂ) / (2 * (kappaPos (2 * j) D.natAbs : ℂ)))
      hpair
    beta_reduce at h
    field_simp at h ⊢
    linear_combination h
  rw [← hDpow] at hpair'
  field_simp at hpair' ⊢
  linear_combination hpair'

/-! ## Dimension one: the existing theorem as a special case -/

/-- **The existing one-dimensional theorem from the splitting criterion.** When both spaces are
spanned by one form, the orthogonal complement of the generator is zero, the splitting is trivial,
and the criterion gives `kohnenZagierPosAllD_of_dim_one`. -/
theorem kohnenZagierPosAllD_of_dim_one' {j : ℕ} (hj : 2 ≤ j)
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (H₀ : PosPlusCuspForm (2 * j)) (hHpet : 0 < plusPetPos H₀)
    (hHdim : ∀ F : PosPlusCuspForm (2 * j), F = F.coeff 1 • H₀)
    (hHreal : ∀ N : ℕ, (H₀.coeff N).im = 0)
    (f₀ : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ)) (hfpet : 0 < petOne f₀)
    (hfdim : ∀ f : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ), f = (qExpansion 1 f).coeff 1 • f₀)
    (hfreal : ∀ n : ℕ, ((qExpansion 1 f₀).coeff n).im = 0) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    H₀.coeff D.natAbs ^ 2 / (plusPetPosNorm H₀ : ℂ) =
      (((2 * j - 1).factorial : ℂ) / (π : ℂ) ^ (2 * j)) *
        (((D.natAbs : ℝ) ^ (((2 * j : ℕ) : ℝ) - 1 / 2) : ℝ) : ℂ) *
        ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
          (twistOne (chiD hD) f₀) ((2 * j : ℕ) : ℂ) / (petOne f₀ : ℂ) := by
  have : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
  have hH0 : H₀ ≠ 0 := by
    rintro rfl
    have h0 : plusPetPos (0 : PosPlusCuspForm (2 * j)) = 0 := by
      have h := plusInnerPos_smul_left (0 : ℂ) (0 : PosPlusCuspForm (2 * j)) 0
      rw [zero_smul, zero_mul, plusInnerPos_self] at h
      exact_mod_cast h
    rw [h0] at hHpet
    exact lt_irrefl _ hHpet
  have hf0 : f₀ ≠ 0 := by
    rintro rfl
    have h := petOne_eq_peterssonInnerFd (0 : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ))
    have h' := CuspForm.peterssonInnerFd_smul_right (0 : ℂ)
      (0 : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ)) 0
    rw [zero_smul, zero_mul] at h'
    rw [h'] at h
    have h0 : petOne (0 : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ)) = 0 := by exact_mod_cast h
    rw [h0] at hfpet
    exact lt_irrefl _ hfpet
  have hkz := kohnenZagierPos_of_orthogonal_splitting hj hD hDpos H₀ hH0 f₀ hf0 hfreal
    (by
      have h := hfdim (shkLinPos hD hDpos (by omega) (even_two_mul j) H₀)
      rw [coeff_shkLinPos, Nat.cast_one, liftCoeffPos_one] at h
      exact h)
    (by
      intro W hW
      have hWeq := hHdim W
      rw [hWeq, plusInnerPos_smul_left, plusInnerPos_self] at hW
      have hc : W.coeff 1 = 0 := by
        rcases mul_eq_zero.mp hW with h | h
        · exact h
        · exact absurd (by exact_mod_cast h) hHpet.ne'
      rw [hWeq, hc, zero_smul, map_zero]
      have h' := CuspForm.peterssonInnerFd_smul_right (0 : ℂ) f₀ 0
      rwa [zero_smul, zero_mul] at h')
  rw [← hkz]
  congr 1
  have hc : H₀.coeff D.natAbs = ((H₀.coeff D.natAbs).re : ℂ) :=
    Complex.ext (by simp) (by simpa using hHreal D.natAbs)
  rw [hc, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs]

end TauTrack.ShimuraKohnen.Averaged
