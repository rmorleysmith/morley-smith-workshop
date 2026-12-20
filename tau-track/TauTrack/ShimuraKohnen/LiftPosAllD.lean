module

public import TauTrack.ShimuraKohnen.LiftFourierPosAllD
public import TauTrack.ShimuraKohnen.LiftUnfoldPosAllD
public import TauTrack.ShimuraKohnen.LiftCRPosAllD
public import TauTrack.ShimuraKohnen.LiftCuspAllD

/-!
# Positive-discriminant theta lift is a cusp form (all fundamental `D > 0`, incl. `D = 1`)

Positive twin of `LiftCuspAllD.lean`, for `H : PosPlusCuspForm lam` with `lam` even, `2 ≤ lam`.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory ArithmeticFunction ModularForm EisensteinSeries
open UpperHalfPlane hiding I
open TauCeti.Multiquadratic
open scoped Real MatrixGroups ComplexConjugate

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace TauTrack.RankinSelberg
open TauTrack.ShimuraKohnen.TwistPosAllD TauTrack.ShimuraKohnen.PosPlusSpace

/-! ## The constant -/

/-- The constant of the `D > 0` lift at `t`: `C_λ^{(D)} = 2√t (2i)^λ`. -/
noncomputable def liftCDPos (t lam : ℕ) : ℂ := 2 * (Real.sqrt t : ℂ) * (2 * I) ^ lam

theorem liftCDPos_ne_zero {t : ℕ} (ht : 0 < t) (lam : ℕ) : liftCDPos t lam ≠ 0 := by
  unfold liftCDPos
  have h2 : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have hr : (Real.sqrt t : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)
    exact_mod_cast this.ne'
  exact mul_ne_zero (mul_ne_zero two_ne_zero hr) (pow_ne_zero _ h2)

theorem liftCDPos_two_mul (t m : ℕ) :
    liftCDPos t (2 * m) = 2 * (Real.sqrt t : ℂ) * (-4) ^ m := by
  unfold liftCDPos
  rw [pow_mul, mul_pow, I_sq]
  norm_num

theorem liftCDPos_six (t : ℕ) : liftCDPos t 6 = -128 * (Real.sqrt t : ℂ) := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, liftCDPos_two_mul]
  ring

theorem liftCDPos_eight (t : ℕ) : liftCDPos t 8 = 512 * (Real.sqrt t : ℂ) := by
  rw [show (8 : ℕ) = 2 * 4 by norm_num, liftCDPos_two_mul]
  ring

theorem liftCDPos_ten (t : ℕ) : liftCDPos t 10 = -2048 * (Real.sqrt t : ℂ) := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num, liftCDPos_two_mul]
  ring

/-! ## The `(n, J)`-sum of strip integrals -/

private theorem natAbs_pos_pos {D : ℤ} (hDpos : 0 < D) : 0 < D.natAbs := by omega

/-- The strip part of the lift: `(2y/√D) ∫_{strip} G_z dμ`. -/
noncomputable def liftStripPos (D : ℤ) (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (H : PosPlusCuspForm lam) (z : ℍ) : ℂ :=
  ((2 * z.im / Real.sqrt D.natAbs : ℝ) : ℂ) *
    ∫ τ in strip, (kdDPos D hD hDpos).unfoldGPos H z τ

/-- **The terms `J ≥ 0` vanish**: `c(0) = 0`, and `V_λ(y, w₀, √D J / 2) = 0` for `J > 0`. -/
theorem integral_strip_tTPos_of_nonneg {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDpos : 0 < D) {lam : ℕ} (H : PosPlusCuspForm lam) (hlam : 1 ≤ lam) (z : ℍ)
    (p : ℕ+ × ℤ) (hp : 0 ≤ p.2) : ∫ τ in strip, tTPos D hD H z p τ = 0 := by
  rw [integral_strip_tTPos hD hDpos H z]
  rcases hp.eq_or_lt with h | h
  · rw [← h]
    simp [H.coeff_zero]
  · obtain ⟨m, rfl⟩ : ∃ m, lam = m + 1 := ⟨lam - 1, by omega⟩
    have hn : (0 : ℝ) < ((p.1 : ℕ) : ℤ) := by exact_mod_cast p.1.pos
    have hκ : (0 : ℝ) < Real.sqrt D.natAbs :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (natAbs_pos_pos hDpos))
    have hJ : (0 : ℝ) < Real.sqrt D.natAbs * (p.2 : ℝ) / 2 := by
      have : (0 : ℝ) < (p.2 : ℝ) := Int.cast_pos.mpr h
      positivity
    rw [vKer_pos z.im_pos (div_pos (mul_pos z.im_pos hn) hκ) hJ m]
    simp

/-- **The terms `J = −K < 0`**:
`(2y/√D) ∫_{strip} F_z(·; n, −K) dμ = C_λ^{(D)} χ_D(n) n^{λ−1} c(D K²) e(Knz)`. -/
theorem prefactor_mul_integral_strip_tTPos_neg {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDpos : 0 < D) {lam : ℕ} (H : PosPlusCuspForm lam) (hlam : 1 ≤ lam)
    (z : ℍ) (n J : ℕ+) :
    ((2 * z.im / Real.sqrt D.natAbs : ℝ) : ℂ) *
        ∫ τ in strip, tTPos D hD H z (n, -((J : ℕ) : ℤ)) τ =
      liftCDPos D.natAbs lam * (fundamentalDiscriminantChar D hD ((n : ℕ) : ℤ) : ℂ) *
        ((n : ℕ) : ℂ) ^ (lam - 1) * H.coeff (D.natAbs * ((J : ℕ)) ^ 2) *
        cexp (2 * π * I * (((J : ℕ) * (n : ℕ) : ℕ) : ℂ) * z) := by
  obtain ⟨m, rfl⟩ : ∃ m, lam = m + 1 := ⟨lam - 1, by omega⟩
  rw [integral_strip_tTPos hD hDpos H z, cexp_pair]
  have hn : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hJ : (0 : ℝ) < ((J : ℕ) : ℝ) := by exact_mod_cast J.pos
  have hv := vKer_neg_allD (natAbs_pos_pos hDpos) z.im_pos hn hJ m
  have e1 : Real.sqrt D.natAbs * (((-((J : ℕ) : ℤ) : ℤ)) : ℝ) / 2 =
      -(Real.sqrt D.natAbs * ((J : ℕ) : ℝ) / 2) := by push_cast; ring
  have e2 : ((((n : ℕ) : ℤ)) : ℝ) = ((n : ℕ) : ℝ) := by push_cast; ring
  have e3 : (-((J : ℕ) : ℤ)).natAbs = (J : ℕ) := by simp
  have hy : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr z.im_pos.ne'
  have hr : rD D ≠ 0 := rD_ne_zero_posD hDpos
  simp only [e1, e2, e3, hv]
  simp only [map_mul, map_pow, map_neg, map_ofNat, conj_I, conj_ofReal, map_intCast, map_div₀,
    Nat.add_sub_cancel, liftCDPos, ← Complex.exp_conj, Complex.ofReal_natCast, map_natCast,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [pow_succ' (rD D / 2), div_pow, div_pow]
  field_simp

/-- **The Fourier expansion of the strip part, as a double series**:
`Σ_{n, J ≥ 1} C_λ^{(D)} χ_D(n) n^{λ−1} c(D J²) e(Jnz)`. -/
theorem hasSum_liftStripPos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (H : PosPlusCuspForm lam) (hlam : 1 ≤ lam) (z : ℍ) :
    HasSum (fun p : ℕ+ × ℕ+ ↦ liftCDPos D.natAbs lam *
        (fundamentalDiscriminantChar D hD ((p.1 : ℕ) : ℤ) : ℂ) * ((p.1 : ℕ) : ℂ) ^ (lam - 1) *
        H.coeff (D.natAbs * ((p.2 : ℕ)) ^ 2) *
          cexp (2 * π * I * (((p.2 : ℕ) * (p.1 : ℕ) : ℕ) : ℂ) * z))
      (liftStripPos D hD hDpos H z) := by
  have h := (hasSum_integral_strip_tTPos hD hDpos H z).mul_left
    ((2 * z.im / Real.sqrt D.natAbs : ℝ) : ℂ)
  have hf : ∀ p ∉ Set.range negPair,
      ((2 * z.im / Real.sqrt D.natAbs : ℝ) : ℂ) * ∫ τ in strip, tTPos D hD H z p τ = 0 := by
    intro p hp
    have h0 : 0 ≤ p.2 := by
      by_contra hneg
      rw [not_le] at hneg
      refine hp ⟨(p.1, ⟨(-p.2).toNat, by omega⟩), Prod.ext rfl ?_⟩
      simp only [negPair, PNat.mk_coe]
      omega
    rw [integral_strip_tTPos_of_nonneg hD hDpos H hlam z p h0, mul_zero]
  have h' := (negPair_injective.hasSum_iff hf).mpr h
  have hfun : (fun p : ℕ+ × ℕ+ ↦ liftCDPos D.natAbs lam *
      (fundamentalDiscriminantChar D hD ((p.1 : ℕ) : ℤ) : ℂ) * ((p.1 : ℕ) : ℂ) ^ (lam - 1) *
      H.coeff (D.natAbs * ((p.2 : ℕ)) ^ 2) *
        cexp (2 * π * I * (((p.2 : ℕ) * (p.1 : ℕ) : ℕ) : ℂ) * z)) =
      (fun p ↦ ((2 * z.im / Real.sqrt D.natAbs : ℝ) : ℂ) *
        ∫ τ in strip, tTPos D hD H z p τ) ∘ negPair := by
    funext p
    exact (prefactor_mul_integral_strip_tTPos_neg hD hDpos H hlam z p.1 p.2).symm
  rw [hfun]
  exact h'

/-! ## Regrouping by `N = nJ` and the `q`-series -/

/-- **The coefficients of the lift**: `A(N) = C_λ^{(D)} Σ_{de = N} χ_D(d) d^{λ−1} c(D e²)`. -/
noncomputable def liftCoeffPos (D : ℤ) (hD : Int.IsFundamentalDiscr D) {lam : ℕ}
    (H : PosPlusCuspForm lam) (N : ℤ) : ℂ :=
  if 0 < N then
    liftCDPos D.natAbs lam * ∑ x ∈ N.toNat.divisorsAntidiagonal,
      (fundamentalDiscriminantChar D hD (x.1 : ZMod D.natAbs) : ℂ) * (x.1 : ℂ) ^ (lam - 1) *
        H.coeff (D.natAbs * x.2 ^ 2)
  else 0

theorem liftCoeffPos_nonpos (D : ℤ) (hD : Int.IsFundamentalDiscr D) {lam : ℕ}
    (H : PosPlusCuspForm lam) : ∀ N ≤ 0, liftCoeffPos D hD H N = 0 := fun N hN ↦ by
  simp [liftCoeffPos, not_lt.mpr hN]

theorem hasSum_liftStripPos_pnat {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (H : PosPlusCuspForm lam) (hlam : 1 ≤ lam) (z : ℍ) :
    HasSum (fun N : ℕ+ ↦ liftCoeffPos D hD H ((N : ℕ) : ℤ) *
        cexp (2 * π * I * ((((N : ℕ) : ℤ) : ℂ) * z)))
      (liftStripPos D hD hDpos H z) := by
  have h := ((Equiv.hasSum_iff sigmaAntidiagonalEquivProd).mpr
    (hasSum_liftStripPos hD hDpos H hlam z)).sigma (fun N ↦ hasSum_fintype _)
  convert h using 1
  funext N
  have hN : 0 < ((N : ℕ) : ℤ) := by exact_mod_cast N.pos
  simp only [liftCoeffPos, hN, ↓reduceIte]
  rw [Int.toNat_natCast, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hc := (Nat.mem_divisorsAntidiagonal.mp c.2).1
  simp only [Function.comp, sigmaAntidiagonalEquivProd, Equiv.coe_fn_mk,
    divisorsAntidiagonalFactors, PNat.mk_coe, Int.cast_natCast]
  rw [mul_comm c.1.2 c.1.1, hc]
  ring_nf

theorem liftStripPos_eq_qser {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (H : PosPlusCuspForm lam) (hlam : 1 ≤ lam) (z : ℍ) :
    liftStripPos D hD hDpos H z = qser (liftCoeffPos D hD H) z := by
  rw [qser]
  exact ((hasSum_int_of_pnat (liftCoeffPos_nonpos D hD H) z
    (hasSum_liftStripPos_pnat hD hDpos H hlam z)).tsum_eq).symm

theorem qsummable_liftCoeffPos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (H : PosPlusCuspForm lam) (hlam : 1 ≤ lam) :
    QSummable (liftCoeffPos D hD H) := by
  intro y hy
  have h := hasSum_int_of_pnat (liftCoeffPos_nonpos D hD H) _
    (hasSum_liftStripPos_pnat hD hDpos H hlam (pt 0 hy))
  refine (summable_norm_iff.mpr h.summable).congr fun N ↦ ?_
  rw [norm_mul, norm_cexp_qn, UpperHalfPlane.coe_im, im_pt]

/-! ## Removal of the `(0, 0)`-term and the equality with the `q`-series -/

open TauTrack.ShimuraKohnen.TwistPosAllD.KDatumPos in
/-- For `D > 1` the `(0, 0)`-term vanishes: the lift equals its strip part. -/
theorem shkLiftPos_eq_liftStripPos_of_one_lt {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hD1 : 1 < D) {lam : ℕ} (H : PosPlusCuspForm lam) (z : ℍ) :
    (kdDPos D hD (by omega)).shkLiftPos H.hMu0 H.hMu1 lam z =
      liftStripPos D hD (by omega) H z := by
  have hDpos : 0 < D := by omega
  rw [(kdDPos D hD hDpos).shkLiftPos_eq_zero_add_strip H z
    (measurable_unfoldGPos_pos hD hDpos H z) (lintegral_strip_unfoldGPos_ne_top hD hDpos H z)]
  simp only [termDensityPos_zero_zero_eq_zero_of_one_lt H hD hD1, integral_zero, mul_zero,
    zero_add]
  rfl

open TauTrack.ShimuraKohnen.TwistPosAllD.KDatumPos in
/-- For `D = 1` the `(0, 0)`-term is `c₀ y^{1−λ}`; holomorphy of the strip part together with the
`S`-law forces `c₀ = 0` (Cauchy–Riemann at `2i`, `LiftCRPosAllD`). -/
theorem shkLiftPos_eq_liftStripPos_one (hD : Int.IsFundamentalDiscr (1 : ℤ)) (hDpos : (0 : ℤ) < 1)
    {lam : ℕ} (H : PosPlusCuspForm lam) (hlam : 2 ≤ lam) (he : Even lam) (z : ℍ) :
    (kdDPos 1 hD hDpos).shkLiftPos H.hMu0 H.hMu1 lam z = liftStripPos 1 hD hDpos H z := by
  set T := kdDPos 1 hD hDpos with hT
  set c₀ : ℂ := ∫ τ in ModularGroup.fdo, T.termDensityPos H UpperHalfPlane.I τ (0, 0) with hc₀
  have ht : T.t = 1 := rfl
  have hsplit : ∀ w : ℍ, T.shkLiftPos H.hMu0 H.hMu1 lam w =
      c₀ * (((w.im ^ (lam - 1))⁻¹ : ℝ) : ℂ) + liftStripPos 1 hD hDpos H w := by
    intro w
    rw [T.shkLiftPos_eq_zero_add_strip H w (measurable_unfoldGPos_pos hD hDpos H w)
      (lintegral_strip_unfoldGPos_ne_top hD hDpos H w)]
    have hint : ∫ τ in ModularGroup.fdo, T.termDensityPos H w τ (0, 0) =
        (((w.im ^ lam)⁻¹ : ℝ) : ℂ) * c₀ := by
      rw [hc₀, ← integral_const_mul]
      exact setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun τ _ ↦
        T.termDensityPos_zero_zero_scale H w τ
    rw [hint]
    obtain ⟨m, rfl⟩ : ∃ m, lam = m + 1 := ⟨lam - 1, by omega⟩
    have hy : (w.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr w.im_pos.ne'
    simp only [liftStripPos, ht, Nat.cast_one, Real.sqrt_one, div_one, Nat.add_sub_cancel,
      Int.natAbs_one, ← hT]
    push_cast
    field_simp
    ring
  have hQ : ∀ w : ℍ, liftStripPos 1 hD hDpos H w = qser (liftCoeffPos 1 hD H) w :=
    fun w ↦ liftStripPos_eq_qser hD hDpos H (by omega) w
  have hF : DifferentiableOn ℂ (qser (liftCoeffPos 1 hD H)) {w : ℂ | 0 < w.im} :=
    differentiableOn_qser (qsummable_liftCoeffPos hD hDpos H (by omega))
      (liftCoeffPos_nonpos 1 hD H)
  have hrel : ∀ w : ℂ, 0 < w.im → qser (liftCoeffPos 1 hD H) (-1 / w) -
      w ^ (2 * lam) * qser (liftCoeffPos 1 hD H) w =
      c₀ * (w ^ (2 * lam) - ((Complex.normSq w : ℝ) : ℂ) ^ (lam - 1)) /
        ((w.im : ℝ) : ℂ) ^ (lam - 1) := by
    intro w hw
    set z' : ℍ := UpperHalfPlane.mk w hw with hz'
    have hSl := T.shkLiftPos_S H.hMu0 H.hMu1 lam z'
    rw [hsplit, hsplit, hQ, hQ] at hSl
    have hc : ((ModularGroup.S • z' : ℍ) : ℂ) = -1 / w := by
      rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, inv_neg, neg_div, one_div]
    have hi : (ModularGroup.S • z').im = w.im / Complex.normSq w := by
      rw [← UpperHalfPlane.coe_im, hc, neg_one_div_im, Complex.normSq_apply]
      ring
    have hzc : (z' : ℂ) = w := rfl
    have hzi : z'.im = w.im := rfl
    rw [hc, hi, hzc, hzi] at hSl
    have hN : (Complex.normSq w : ℝ) ≠ 0 := (Complex.normSq_pos.mpr (by
      intro h; rw [h] at hw; simp at hw)).ne'
    have hNc : ((Complex.normSq w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN
    have hy : (w.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
    push_cast at hSl
    obtain ⟨k, hk⟩ : ∃ k, lam - 1 = k := ⟨_, rfl⟩
    rw [hk] at hSl ⊢
    rw [div_pow, inv_div] at hSl
    have ha : ((w.im : ℝ) : ℂ) ^ k ≠ 0 := pow_ne_zero _ hy
    have hb : ((Complex.normSq w : ℝ) : ℂ) ^ k ≠ 0 := pow_ne_zero _ hNc
    rw [eq_div_iff ha]
    generalize qser (liftCoeffPos 1 hD H) (-1 / w) = Fs at hSl ⊢
    generalize qser (liftCoeffPos 1 hD H) w = Fw at hSl ⊢
    generalize ((w.im : ℝ) : ℂ) ^ k = a at *
    generalize ((Complex.normSq w : ℝ) : ℂ) ^ k = b at *
    field_simp at hSl
    linear_combination hSl
  have hc0 : c₀ = 0 :=
    eq_zero_of_holomorphic_rel c₀ lam hlam he (qser (liftCoeffPos 1 hD H)) hF hrel
  rw [hsplit z, hc0]
  simp

theorem shkLiftPos_eq_liftStripPos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (H : PosPlusCuspForm lam) (hlam : 2 ≤ lam) (he : Even lam) (z : ℍ) :
    (kdDPos D hD hDpos).shkLiftPos H.hMu0 H.hMu1 lam z = liftStripPos D hD hDpos H z := by
  rcases eq_or_lt_of_le (show 1 ≤ D by omega) with h | h
  · subst h
    exact shkLiftPos_eq_liftStripPos_one hD hDpos H hlam he z
  · exact shkLiftPos_eq_liftStripPos_of_one_lt hD h H z

/-- **The Fourier expansion of the positive lift**:
`Φ_D(z) = qser A z`, `A(N) = C_λ^{(D)} Σ_{de = N} χ_D(d) d^{λ−1} c(D e²)`. -/
theorem shkLiftPos_eq_qser {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (H : PosPlusCuspForm lam) (hlam : 2 ≤ lam) (he : Even lam) (z : ℍ) :
    (kdDPos D hD hDpos).shkLiftPos H.hMu0 H.hMu1 lam z = qser (liftCoeffPos D hD H) z := by
  rw [shkLiftPos_eq_liftStripPos hD hDpos H hlam he, liftStripPos_eq_qser hD hDpos H (by omega)]

theorem qser_liftCoeffPos_S {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (H : PosPlusCuspForm lam) (hlam : 2 ≤ lam) (he : Even lam)
    (τ : ℂ) (hτ : 0 < τ.im) :
    qser (liftCoeffPos D hD H) (-1 / τ) =
      τ ^ ((2 * lam : ℕ) : ℤ) * qser (liftCoeffPos D hD H) τ := by
  have h1 := (kdDPos D hD hDpos).shkLiftPos_S H.hMu0 H.hMu1 lam (UpperHalfPlane.mk τ hτ)
  rw [shkLiftPos_eq_qser hD hDpos H hlam he, shkLiftPos_eq_qser hD hDpos H hlam he,
    UpperHalfPlane.modular_S_smul] at h1
  rw [zpow_natCast, show -1 / τ = (-τ)⁻¹ by rw [inv_neg, neg_div, one_div]]
  exact h1

/-- **Holomorphy and cuspidality for every fundamental `D > 0` (including `D = 1`)**:
`Φ_D(H)` is a cusp form of weight `2λ` for `SL(2, ℤ)`. -/
noncomputable def shkCuspPosAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (H : PosPlusCuspForm lam) (hlam : 2 ≤ lam) (he : Even lam) :
    CuspForm 𝒮ℒ ((2 * lam : ℕ) : ℤ) :=
  cuspFormOfQSeries _ (liftCoeffPos D hD H) (qsummable_liftCoeffPos hD hDpos H (by omega))
    (liftCoeffPos_nonpos D hD H) (qser_liftCoeffPos_S hD hDpos H hlam he)

theorem shkCuspPosAllD_apply {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (H : PosPlusCuspForm lam) (hlam : 2 ≤ lam) (he : Even lam) (z : ℍ) :
    shkCuspPosAllD hD hDpos H hlam he z =
      (kdDPos D hD hDpos).shkLiftPos H.hMu0 H.hMu1 lam z :=
  (shkLiftPos_eq_qser hD hDpos H hlam he z).symm

/-- `A(1) = C_λ^{(D)} c(D)`. -/
theorem liftCoeffPos_one {D : ℤ} (hD : Int.IsFundamentalDiscr D) {lam : ℕ}
    (H : PosPlusCuspForm lam) :
    liftCoeffPos D hD H 1 = liftCDPos D.natAbs lam * H.coeff D.natAbs := by
  simp only [liftCoeffPos, zero_lt_one, ↓reduceIte]
  rw [show (1 : ℤ).toNat = 1 from rfl]
  simp

theorem hasSum_qParam_shkCuspPosAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (H : PosPlusCuspForm lam) (hlam : 2 ≤ lam) (he : Even lam) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ liftCoeffPos D hD H m • Function.Periodic.qParam 1 τ ^ m)
      (shkCuspPosAllD hD hDpos H hlam he τ) := by
  rw [shkCuspPosAllD_apply, shkLiftPos_eq_liftStripPos hD hDpos H hlam he]
  have h := hasSum_int_of_pnat (liftCoeffPos_nonpos D hD H) τ
    (hasSum_liftStripPos_pnat hD hDpos H (by omega) τ)
  have hinj : Function.Injective (fun m : ℕ ↦ (m : ℤ)) := Nat.cast_injective
  have hf : ∀ x ∉ Set.range (fun m : ℕ ↦ (m : ℤ)),
      liftCoeffPos D hD H x * cexp (2 * π * I * (x * τ)) = 0 := by
    intro x hx
    have hx0 : x ≤ 0 := by
      by_contra h0
      exact hx ⟨x.toNat, by simp only; omega⟩
    rw [liftCoeffPos_nonpos D hD H x hx0, zero_mul]
  convert (hinj.hasSum_iff hf).mpr h using 1
  funext m
  simp only [Function.comp_apply, smul_eq_mul, Function.Periodic.qParam]
  rw [← Complex.exp_natCast_mul]
  push_cast
  ring_nf

theorem qExpansion_coeff_shkCuspPosAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDpos : 0 < D) {lam : ℕ} (H : PosPlusCuspForm lam) (hlam : 2 ≤ lam) (he : Even lam)
    (m : ℕ) :
    (qExpansion 1 (shkCuspPosAllD hD hDpos H hlam he)).coeff m = liftCoeffPos D hD H m :=
  (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
    (hasSum_qParam_shkCuspPosAllD hD hDpos H hlam he) m).symm

/-! ## Unconditional `1`-dimensional witnesses: `λ = 6, 8, 10` -/

theorem sqrt_natAbs_eq_of_pos {D : ℤ} (hDpos : 0 < D) :
    Real.sqrt (D.natAbs : ℝ) = Real.sqrt (D : ℝ) := by
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg hDpos.le]

/-- `Φ_D(h₆) = −128 √D · c(D) · Δ` (unconditional, valid even when `c(D) = 0`). -/
theorem shkLiftPos_hSix_eq {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) (z : ℍ) :
    (kdDPos D hD hDpos).shkLiftPos hSix.hMu0 hSix.hMu1 6 z =
      -128 * (Real.sqrt (D : ℝ) : ℂ) * hSix.coeff D.natAbs * deltaForm z := by
  have hl : 2 ≤ 6 := by norm_num
  have he : Even 6 := by decide
  rw [← shkCuspPosAllD_apply hD hDpos hSix hl he]
  set f : CuspForm 𝒮ℒ 12 := shkCuspPosAllD hD hDpos hSix hl he
  have hc := cuspForm_eq_smul_deltaForm f
  have h1 : (qExpansion 1 f).coeff 1 = -128 * (Real.sqrt (D : ℝ) : ℂ) * hSix.coeff D.natAbs := by
    have := qExpansion_coeff_shkCuspPosAllD hD hDpos hSix hl he 1
    rw [Nat.cast_one, liftCoeffPos_one, liftCDPos_six, sqrt_natAbs_eq_of_pos hDpos] at this
    exact this
  have hz := congrArg (fun g : CuspForm 𝒮ℒ 12 ↦ g z) hc
  simp only [smul_apply, smul_eq_mul] at hz
  rw [hz, h1]

/-- `Φ_D(h₈) = 512 √D · c(D) · ΔE₄` (unconditional). -/
theorem shkLiftPos_hEight_eq {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) (z : ℍ) :
    (kdDPos D hD hDpos).shkLiftPos hEight.hMu0 hEight.hMu1 8 z =
      512 * (Real.sqrt (D : ℝ) : ℂ) * hEight.coeff D.natAbs * deltaE4Form z := by
  have hl : 2 ≤ 8 := by norm_num
  have he : Even 8 := by decide
  rw [← shkCuspPosAllD_apply hD hDpos hEight hl he]
  set f : CuspForm 𝒮ℒ 16 := shkCuspPosAllD hD hDpos hEight hl he
  have hc := cuspForm_eq_smul_deltaE4Form f
  have h1 : (qExpansion 1 f).coeff 1 = 512 * (Real.sqrt (D : ℝ) : ℂ) * hEight.coeff D.natAbs := by
    have := qExpansion_coeff_shkCuspPosAllD hD hDpos hEight hl he 1
    rw [Nat.cast_one, liftCoeffPos_one, liftCDPos_eight, sqrt_natAbs_eq_of_pos hDpos] at this
    exact this
  have hz := congrArg (fun g : CuspForm 𝒮ℒ 16 ↦ g z) hc
  simp only [smul_apply, smul_eq_mul] at hz
  rw [hz, h1]

/-- `Φ_D(h₁₀) = −2048 √D · c(D) · ΔE₄²` (unconditional). -/
theorem shkLiftPos_hTenPos_eq {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) (z : ℍ) :
    (kdDPos D hD hDpos).shkLiftPos hTenPos.hMu0 hTenPos.hMu1 10 z =
      -2048 * (Real.sqrt (D : ℝ) : ℂ) * hTenPos.coeff D.natAbs * deltaE4SqForm z := by
  have hl : 2 ≤ 10 := by norm_num
  have he : Even 10 := by decide
  rw [← shkCuspPosAllD_apply hD hDpos hTenPos hl he]
  set f : CuspForm 𝒮ℒ 20 := shkCuspPosAllD hD hDpos hTenPos hl he
  have hc := cuspForm_eq_smul_deltaE4SqForm f
  have h1 : (qExpansion 1 f).coeff 1 =
      -2048 * (Real.sqrt (D : ℝ) : ℂ) * hTenPos.coeff D.natAbs := by
    have := qExpansion_coeff_shkCuspPosAllD hD hDpos hTenPos hl he 1
    rw [Nat.cast_one, liftCoeffPos_one, liftCDPos_ten, sqrt_natAbs_eq_of_pos hDpos] at this
    exact this
  have hz := congrArg (fun g : CuspForm 𝒮ℒ 20 ↦ g z) hc
  simp only [smul_apply, smul_eq_mul] at hz
  rw [hz, h1]

end TauTrack.ShimuraKohnen
