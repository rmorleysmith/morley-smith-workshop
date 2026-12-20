module

public import TauTrack.ShimuraKohnen.LiftDefsPosAllD
public import TauTrack.ShimuraKohnen.LiftUnfoldD
public import TauTrack.ShimuraKohnen.AdjointPosAllD
public import TauTrack.ShimuraKohnen.TwistPosAllD
public import TauTrack.ShimuraKohnen.PosPlusSpace

/-!
# Positive-discriminant lift: the unfolding of the theta lift of a `KDatumPos`

Positive twin of `LiftUnfoldD.lean` for `T : KDatumPos`, `H : PosPlusCuspForm lam`.

The `(0, 0)`-term need **not** vanish (for `D = 1` it does not), so the unfolding carries an
extra summand: `F_z(τ) = (y/√t) F_z(τ; 0, 0) + (2y/√t) Σ_q G_z(q⁻¹ τ)`.

Contents: the termwise kernel series `hasSum_twKerTermPos`, `hasSum_twKerVDPos`; the termwise
`S`/`T`-laws; `termDensityPos` and its `SL₂(ℤ)`-law `termDensityPos_smul`; the unfolded function
`unfoldGPos`; `liftDensityPos_eq_zero_add_tsum_unfoldGPos`; `shkLiftPos_eq_zero_add_strip`; and
the `(0, 0)`-term facts (`termDensityPos_zero_zero_scale`, vanishing for `D > 1`).
-/

@[expose] public section

open Complex Filter Topology MeasureTheory
open scoped Real MatrixGroups UpperHalfPlane ComplexConjugate ENNReal

namespace TauTrack.ShimuraKohnen.TwistPosAllD.KDatumPos

open TauTrack.ShimuraKohnen TauTrack.ShimuraKohnen.PosPlusSpace TauTrack.Siegel
  TauTrack.Siegel.PlusSpace

variable (T : KDatumPos)

/-! ## The kernel at the `s^λ` level -/

theorem hasSum_twKerTermPos {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) (μ : ℤ) :
    HasSum (T.twKerTermPos lam μ τ z)
      (iteratedDeriv lam (fun s ↦ ∑' p, T.twTermDPos μ τ z s p) 0) :=
  hasSum_iteratedDeriv_of_bound (F := fun p s ↦ T.twTermDPos μ τ z s p)
    (fun p ↦ T.differentiable_twTermDPos hτ z μ p)
    (fun S ↦ T.exists_twTermDPos_bound hτ z μ S) lam 0

theorem hasSum_twKerVDPos {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) (μ : ℤ) :
    HasSum (fun p ↦ ((z.im / Real.sqrt T.t : ℝ) : ℂ) * T.twKerTermPos lam μ τ z p)
      (T.twKerVDPos lam μ τ z) := by
  have h := (T.hasSum_twKerTermPos hτ z lam μ).mul_left ((z.im / Real.sqrt T.t : ℝ) : ℂ)
  convert h using 1
  unfold twKerVDPos twKerDPos
  have hfun : T.twThetaDPos μ τ z = fun s ↦
      (((z.im / Real.sqrt T.t) / Real.sqrt τ.im : ℝ) : ℂ) * ∑' p, T.twTermDPos μ τ z s p :=
    funext fun s ↦ T.twThetaDPos_eq hτ z s μ
  have hv : (Real.sqrt τ.im : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hτ).ne'
  rw [hfun, iteratedDeriv_const_mul_field]
  push_cast
  field_simp

/-! ## The termwise `S`- and `T`-laws -/

theorem twKerTermPos_S {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) (μ : ℤ)
    (hμ : μ = 0 ∨ μ = 1) (p : ℤ × ℤ) :
    T.twKerTermPos lam μ (-1 / τ) z (-p.2, p.1) = τ ^ lam * (Complex.sqrt τ * ((1 - I) / 2)) *
      (T.twKerTermPos lam 0 τ z p + (1 - 2 * (μ : ℂ)) * T.twKerTermPos lam 1 τ z p) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hτ' : 0 < (-1 / τ).im := by rw [neg_one_div_im]; positivity
  set C := (-I * (τ / 2)) ^ (1 / 2 : ℂ)
  set σ := 1 - 2 * (μ : ℂ)
  have hfun : (fun s ↦ T.twTermDPos μ (-1 / τ) z (τ⁻¹ * s) (-p.2, p.1)) =
      fun s ↦ C * (T.twTermDPos 0 τ z s p + σ * T.twTermDPos 1 τ z s p) := by
    funext s
    rw [show τ⁻¹ * s = s / τ by field_simp, T.twTermDPos_S T.sId hτ z s μ hμ p]
  have h1 := congrFun (iteratedDeriv_comp_const_mul
    ((T.differentiable_twTermDPos hτ' z μ (-p.2, p.1)).contDiff (n := lam)) τ⁻¹) 0
  have hc0 := (T.differentiable_twTermDPos hτ z 0 p).contDiff (n := lam)
  have hc1 := (T.differentiable_twTermDPos hτ z 1 p).contDiff (n := lam)
  rw [hfun, mul_zero, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_add hc0.contDiffAt (contDiffAt_const.mul hc1.contDiffAt),
    iteratedDeriv_const_mul_field] at h1
  have hp : τ ^ lam * τ⁻¹ ^ lam = 1 := by rw [← mul_pow, mul_inv_cancel₀ hτ0, one_pow]
  rw [← cpow_half_eq_sqrt_mul_one_sub_I hτ]
  unfold twKerTermPos
  linear_combination (-τ ^ lam) * h1 -
    iteratedDeriv lam (fun s ↦ T.twTermDPos μ (-1 / τ) z s (-p.2, p.1)) 0 * hp

theorem twKerTermPos_T (lam : ℕ) (μ : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (p : ℤ × ℤ) :
    T.twKerTermPos lam μ (τ + 1) z p = I ^ μ * T.twKerTermPos lam μ τ z (p.1, p.2 + p.1) := by
  unfold twKerTermPos
  have h : (fun s ↦ T.twTermDPos μ (τ + 1) z s p) =
      fun s ↦ I ^ μ * T.twTermDPos μ τ z s (p.1, p.2 + p.1) :=
    funext fun s ↦ T.twTermDPos_T hτ z s μ p
  rw [h, iteratedDeriv_const_mul_field]

/-! ## The termwise density -/

variable {lam : ℕ} (H : PosPlusCuspForm lam)

theorem hasSum_termDensityPos (z τ : ℍ) :
    HasSum (fun p ↦ ((z.im / Real.sqrt T.t : ℝ) : ℂ) * T.termDensityPos H z τ p)
      (T.liftDensityPos H.hMu0 H.hMu1 lam z τ) := by
  have hτ : 0 < (τ : ℂ).im := τ.im_pos
  have h0 := Complex.hasSum_conj'.mpr (T.hasSum_twKerVDPos hτ z lam 0)
  have h1 := Complex.hasSum_conj'.mpr (T.hasSum_twKerVDPos hτ z lam 1)
  have h := ((h0.mul_left (H.hMu0 τ)).add (h1.mul_left (H.hMu1 τ))).mul_right
    ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
  convert h using 1
  · funext p
    unfold termDensityPos
    simp only [map_mul, Complex.conj_ofReal]
    ring
  · rfl

theorem termDensityPos_T (z τ : ℍ) (p : ℤ × ℤ) :
    T.termDensityPos H z (ModularGroup.T • τ) p = T.termDensityPos H z τ (p.1, p.2 + p.1) := by
  have hc : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]; push_cast; ring
  have hi : (ModularGroup.T • τ).im = τ.im := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.vadd_im]
  have hτ : 0 < (τ : ℂ).im := τ.im_pos
  unfold termDensityPos
  rw [hc, hi, H.hMu0_T, H.hMu1_T, T.twKerTermPos_T lam 0 hτ, T.twKerTermPos_T lam 1 hτ]
  simp only [zpow_zero, zpow_one, one_mul, map_mul, Complex.conj_I]
  set R := ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
  linear_combination (-(H.hMu1 τ * conj (T.twKerTermPos lam 1 τ z (p.1, p.2 + p.1)) * R)) * I_sq

theorem termDensityPos_S (z τ : ℍ) (p : ℤ × ℤ) :
    T.termDensityPos H z (ModularGroup.S • τ) (-p.2, p.1) = T.termDensityPos H z τ p := by
  have hτ : 0 < (τ : ℂ).im := τ.im_pos
  have hτ0 : (τ : ℂ) ≠ 0 := fun h ↦ by simp [h] at hτ
  set N := ‖(τ : ℂ)‖ with hN
  have hNpos : 0 < N := norm_pos_iff.mpr hτ0
  have hc : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, inv_neg, neg_div, one_div]
  have hi : (ModularGroup.S • τ).im = τ.im / N ^ 2 := by
    rw [← UpperHalfPlane.coe_im, hc, hN, ← Complex.normSq_eq_norm_sq, neg_div, one_div, neg_im,
      inv_im, neg_div, neg_neg, UpperHalfPlane.coe_im]
  set m : ℕ := 2 * lam + 1
  have hs : ‖Complex.sqrt τ‖ ^ 2 = N := by rw [← norm_pow, Complex.sq_sqrt]
  have hz : ‖Complex.sqrt τ ^ m‖ ^ 2 = N ^ m := by
    rw [norm_pow, ← pow_mul, mul_comm, pow_mul, hs]
  have hI : ‖(1 - I) / 2‖ ^ 2 = 1 / 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    norm_num
  have hr : (τ.im / N ^ 2) ^ ((lam : ℝ) + 1 / 2) = τ.im ^ ((lam : ℝ) + 1 / 2) / N ^ m := by
    rw [Real.div_rpow τ.im_pos.le (sq_nonneg N), ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
      show ((2 : ℕ) : ℝ) * ((lam : ℝ) + 1 / 2) = (m : ℝ) by push_cast [m]; ring,
      Real.rpow_natCast]
  have hNm : ((N : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hNpos.ne')
  set B : ℂ := Complex.sqrt τ ^ m * ((1 - I) / 2)
  have hA : (τ : ℂ) ^ lam * (Complex.sqrt τ * ((1 - I) / 2)) = B := by
    simp only [B, m]
    rw [pow_succ, pow_mul, Complex.sq_sqrt]
    ring
  have hBB : B * conj B = (N : ℂ) ^ m / 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, mul_pow, hz, hI]
    push_cast
    ring
  have hsq : ∀ w : ℂ, TauTrack.Braiding.Metaplectic.halfPow w = Complex.sqrt w := fun w ↦ by
    rw [TauTrack.Braiding.Metaplectic.halfPow, Complex.sqrt, one_div]
  have hV0 : T.twKerTermPos lam 0 (-1 / (τ : ℂ)) z (-p.2, p.1) =
      B * (T.twKerTermPos lam 0 τ z p + T.twKerTermPos lam 1 τ z p) := by
    rw [T.twKerTermPos_S hτ z lam 0 (Or.inl rfl), hA]; push_cast; ring
  have hV1 : T.twKerTermPos lam 1 (-1 / (τ : ℂ)) z (-p.2, p.1) =
      B * (T.twKerTermPos lam 0 τ z p - T.twKerTermPos lam 1 τ z p) := by
    rw [T.twKerTermPos_S hτ z lam 1 (Or.inr rfl), hA]; push_cast; ring
  have hh0 : H.hMu0 (-1 / (τ : ℂ)) = B * (H.hMu0 τ + H.hMu1 τ) := by
    rw [H.hMu0_S hτ, hsq]
  have hh1 : H.hMu1 (-1 / (τ : ℂ)) = B * (H.hMu0 τ - H.hMu1 τ) := by
    rw [H.hMu1_S hτ, hsq]
  have hinv : (N : ℂ) ^ m * ((N : ℂ) ^ m)⁻¹ = 1 := mul_inv_cancel₀ hNm
  unfold termDensityPos
  rw [hc, hi, hh0, hh1, hV0, hV1, hr]
  simp only [map_mul, map_add, map_sub]
  push_cast
  set X := ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
  set P := H.hMu0 τ * conj (T.twKerTermPos lam 0 τ z p) +
    H.hMu1 τ * conj (T.twKerTermPos lam 1 τ z p)
  linear_combination (2 * P * X * ((N : ℂ) ^ m)⁻¹) * hBB + (P * X) * hinv

theorem termDensityPos_smul (z : ℍ) (g : SL(2, ℤ)) (τ : ℍ) (p : ℤ × ℤ) :
    T.termDensityPos H z (g • τ) p = T.termDensityPos H z τ (rowAct p g) := by
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction generalizing τ p with
  | mem g hg =>
    rcases hg with rfl | rfl
    · rw [rowAct_S]
      have := T.termDensityPos_S H z τ (p.2, -p.1)
      simp only [neg_neg] at this
      exact this
    · rw [rowAct_T]
      exact T.termDensityPos_T H z τ p
  | one => rw [one_smul, rowAct_one]
  | mul g h _ _ ihg ihh => rw [mul_smul, ihg, ihh, rowAct_mul]
  | inv g _ ihg =>
    have := ihg (g⁻¹ • τ) (rowAct p g⁻¹)
    rw [smul_inv_smul, ← rowAct_mul, inv_mul_cancel, rowAct_one] at this
    exact this.symm

/-! ## CS-4(3): the unfolded function and the strip integral -/

section Assembly

open TauTrack.RankinSelberg EisensteinSeries
open scoped Pointwise Function

/-- **The unfolded function** `G_z(τ) = Σ_{n ≥ 1} F_z(τ; 0, n)`. -/
noncomputable def unfoldGPos (z τ : ℍ) : ℂ :=
  ∑' n : ℕ+, T.termDensityPos H z τ (0, ((n : ℕ) : ℤ))

theorem unfoldGPos_periodic (z : ℍ) (m : ℤ) (τ : ℍ) :
    T.unfoldGPos H z ((m : ℝ) +ᵥ τ) = T.unfoldGPos H z τ := by
  unfold unfoldGPos
  refine tsum_congr fun n ↦ ?_
  rw [← UpperHalfPlane.modular_T_zpow_smul, T.termDensityPos_smul H, rowAct_zero_left,
    ModularGroup.coe_T_zpow]
  simp

/-- **The lift density, unfolded**: `F_z(τ) = (y/√t) F_z(τ; 0, 0) + (2y/√t) Σ_q G_z(q⁻¹ τ)`. -/
theorem liftDensityPos_eq_zero_add_tsum_unfoldGPos (z τ : ℍ) :
    T.liftDensityPos H.hMu0 H.hMu1 lam z τ =
      ((z.im / Real.sqrt T.t : ℝ) : ℂ) * T.termDensityPos H z τ (0, 0) +
      ((2 * z.im / Real.sqrt T.t : ℝ) : ℂ) *
        ∑' q : PSL(2, ℤ) ⧸ GammaInf, T.unfoldGPos H z (((q.out : PSL(2, ℤ)))⁻¹ • τ) := by
  have hc : ((z.im / Real.sqrt T.t : ℝ) : ℂ) ≠ 0 := by
    have := z.im_pos
    have := T.sqrt_t_pos
    exact_mod_cast (by positivity : z.im / Real.sqrt T.t ≠ 0)
  have hS := T.hasSum_termDensityPos H z τ
  have hsum : Summable (T.termDensityPos H z τ) := (summable_mul_left_iff hc).mp hS.summable
  set g : ℤ × ℤ → ℂ := fun p ↦ if p = 0 then 0 else T.termDensityPos H z τ p with hg
  have hgs : Summable g := by
    have e : g = Function.update (T.termDensityPos H z τ) 0 0 := by
      funext p; simp [hg, Function.update_apply]
    rw [e]
    exact hsum.update 0 0
  obtain ⟨hs, hdec⟩ := tsum_eq_tsum_pairs hgs (by simp [hg])
  have hne : ∀ q : Pairs × ℕ+, mulPair q ≠ 0 := fun q h ↦ by
    obtain ⟨v, n⟩ := q
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [mulPair, Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hn : ((n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast n.pos.ne'
    have a0 := (mul_eq_zero.mp h1).resolve_left hn
    have a1 := (mul_eq_zero.mp h2).resolve_left hn
    have hv := (gammaSet_one_mem_iff 1 _).mp v.2
    rw [a0, a1] at hv
    simp at hv
  have hrow : ∀ (v : Pairs) (n : ℕ+), T.termDensityPos H z τ (mulPair (v, n)) =
      T.termDensityPos H z (pairLift v • τ) (0, ((n : ℕ) : ℤ)) := by
    intro v n
    rw [T.termDensityPos_smul H, rowAct_zero_left]
    have h0 := congrFun (pairLift_row v) 0
    have h1 := congrFun (pairLift_row v) 1
    simp only [mulPair]
    rw [h0, h1]
  have hpair : ∀ v : Pairs, ∑' n : ℕ+, g (mulPair (v, n)) =
      T.unfoldGPos H z (pairLift v • τ) := fun v ↦ by
    unfold unfoldGPos
    refine tsum_congr fun n ↦ ?_
    rw [← hrow v n]
    simp [hg, hne (v, n)]
  have hper := T.unfoldGPos_periodic H z
  have hsv : Summable fun v : Pairs ↦
      T.unfoldGPos H z ((((cosetOfPair v).out : PSL(2, ℤ)))⁻¹ • τ) := by
    simp only [out_inv_smul_cosetOfPair hper]
    exact hs.prod.congr fun v ↦ by simpa using hpair v
  have hcos := tsum_cosetOfPair_complex
    (fun q ↦ T.unfoldGPos H z (((q.out : PSL(2, ℤ)))⁻¹ • τ)) hsv
  simp only [out_inv_smul_cosetOfPair hper] at hcos
  have hsplit := hsum.tsum_eq_add_tsum_ite 0
  rw [Prod.mk_zero_zero, ← hS.tsum_eq, tsum_mul_left, hsplit]
  have hgg : (∑' p, (if p = 0 then 0 else T.termDensityPos H z τ p)) = ∑' p, g p := rfl
  rw [hgg, hdec]
  simp only [hpair]
  rw [hcos]
  push_cast
  ring

/-- The coset sum `Σ_q G(q⁻¹ τ)` is integrable on `𝒟ᵒ` when `G` is integrable on the strip. -/
theorem integrableOn_fdo_tsum {G : ℍ → ℂ} (hGm : Measurable G)
    (hG : ∀ (n : ℤ) (z : ℍ), G ((n : ℝ) +ᵥ z) = G z) (hfin : ∫⁻ z in strip, ‖G z‖ₑ ≠ ⊤) :
    IntegrableOn (fun z ↦ ∑' q : PSL(2, ℤ) ⧸ GammaInf, G (((q.out : PSL(2, ℤ)))⁻¹ • z))
      ModularGroup.fdo volume := by
  set g : (PSL(2, ℤ) ⧸ GammaInf) → ℍ → ℂ := fun q z ↦ G (((q.out : PSL(2, ℤ)))⁻¹ • z) with hgdef
  have hgm : ∀ q, Measurable (g q) := fun q ↦ hGm.comp (measurable_const_smul _)
  have hU := ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo GammaInf
  have hd : Pairwise (AEDisjoint volume on fun q : PSL(2, ℤ) ⧸ GammaInf ↦
      ((q.out : PSL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ)) := fun q q' hqq' ↦ by
    have hne : ((q.out : PSL(2, ℤ)))⁻¹ ≠ ((q'.out : PSL(2, ℤ)))⁻¹ := fun h ↦
      hqq' (by rw [← Quotient.out_eq q, ← Quotient.out_eq q', inv_inj.mp h])
    exact ModularGroup.isFundamentalDomain_fdo.aedisjoint hne
  have hm : ∀ q : PSL(2, ℤ) ⧸ GammaInf, NullMeasurableSet
      (((q.out : PSL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ)) volume := fun q ↦
    (ModularGroup.isOpen_fdo.measurableSet.const_smul _).nullMeasurableSet
  have hsl : ∀ g : PSL(2, ℤ), ∫⁻ z in g • (ModularGroup.fdo : Set ℍ), ‖G z‖ₑ =
      ∫⁻ z in ModularGroup.fdo, ‖G (g • z)‖ₑ := fun g ↦ by
    rw [← Set.image_smul, ← (measurePreserving_smul g volume).setLIntegral_comp_emb
      (measurableEmbedding_const_smul g) (fun z ↦ ‖G z‖ₑ) _]
  have hinv := TauTrack.S69.UnfoldGamma0.GammaInf_invariant hG
  have hL : ∫⁻ z in strip, ‖G z‖ₑ = ∑' q : PSL(2, ℤ) ⧸ GammaInf,
      ∫⁻ z in ModularGroup.fdo, ‖g q z‖ₑ := by
    rw [isFundamentalDomain_strip.setLIntegral_eq hU _ (fun g z ↦ by simp only [hinv]),
      lintegral_iUnion₀ hm hd]
    simp only [hsl, hgdef]
  have hlt : ∫⁻ z in ModularGroup.fdo, ∑' q, ‖g q z‖ₑ ≠ ⊤ := by
    rw [lintegral_tsum fun q ↦ (hgm q).eNorm.aemeasurable, ← hL]
    exact hfin
  have hae : ∀ᵐ z ∂(volume.restrict ModularGroup.fdo), ∑' q, ‖g q z‖ₑ < ⊤ :=
    ae_lt_top' (Measurable.tsum fun q ↦ (hgm q).eNorm).aemeasurable hlt
  have hsm : ∀ᵐ z ∂(volume.restrict ModularGroup.fdo), Summable fun q ↦ g q z := by
    filter_upwards [hae] with z hz
    have h1 : Summable fun q ↦ ‖g q z‖₊ :=
      ENNReal.tsum_coe_ne_top_iff_summable.1 hz.ne
    exact (NNReal.summable_coe.2 h1).of_norm
  refine ⟨?_, ?_⟩
  · refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset (PSL(2, ℤ) ⧸ GammaInf)))
      (f := fun s z ↦ ∑ q ∈ s, g q z)
      (fun s ↦ (Finset.measurable_sum _ fun q _ ↦ hgm q).aestronglyMeasurable) ?_
    filter_upwards [hsm] with z hz
    exact hz.hasSum
  · refine lt_of_le_of_lt (lintegral_mono fun z ↦ eNorm_tsum_le_tsum_eNorm) hlt.lt_top

/-- **CS-4(3), the unfolding with the `(0, 0)`-term**:
`Φ(z) = (y/√t) ∫_{𝒟ᵒ} F_z(τ; 0, 0) dμ + (2y/√t) ∫_{strip} G_z dμ`. -/
theorem shkLiftPos_eq_zero_add_strip (z : ℍ) (hGm : Measurable (T.unfoldGPos H z))
    (hfin : ∫⁻ τ in strip, ‖T.unfoldGPos H z τ‖ₑ ≠ ⊤) :
    T.shkLiftPos H.hMu0 H.hMu1 lam z =
      ((z.im / Real.sqrt T.t : ℝ) : ℂ) *
        (∫ τ in ModularGroup.fdo, T.termDensityPos H z τ (0, 0)) +
      ((2 * z.im / Real.sqrt T.t : ℝ) : ℂ) * ∫ τ in strip, T.unfoldGPos H z τ := by
  have hper := T.unfoldGPos_periodic H z
  have hSint := integrableOn_fdo_tsum hGm hper hfin
  have hc0 : Continuous fun τ : ℍ ↦ H.hMu0 τ := H.continuous_comp 0
  have hc1 : Continuous fun τ : ℍ ↦ H.hMu1 τ := H.continuous_comp 1
  have hdec : ∃ C, 0 ≤ C ∧ ∃ c, 0 < c ∧ ∀ τ : ℍ, 1 / 2 ≤ τ.im →
      ‖H.hMu0 τ‖ ≤ C * Real.exp (-(c * τ.im)) ∧ ‖H.hMu1 τ‖ ≤ C * Real.exp (-(c * τ.im)) := by
    obtain ⟨C, hC0, hC⟩ := H.exists_norm_comp_le_exp (y₀ := 1 / 2) (by norm_num)
    exact ⟨C, hC0, π / 2, by positivity, fun τ hτ ↦ ⟨hC τ hτ 0, hC τ hτ 1⟩⟩
  have hI := T.integrableOn_liftDensityPos (lam := lam) hc0 hc1 hdec z
  have hc : ((z.im / Real.sqrt T.t : ℝ) : ℂ) ≠ 0 := by
    have := z.im_pos
    have := T.sqrt_t_pos
    exact_mod_cast (by positivity : z.im / Real.sqrt T.t ≠ 0)
  set c : ℂ := ((z.im / Real.sqrt T.t : ℝ) : ℂ)
  set c2 : ℂ := ((2 * z.im / Real.sqrt T.t : ℝ) : ℂ)
  set S : ℍ → ℂ := fun τ ↦
    ∑' q : PSL(2, ℤ) ⧸ GammaInf, T.unfoldGPos H z (((q.out : PSL(2, ℤ)))⁻¹ • τ) with hS
  have hf0 : IntegrableOn (fun τ ↦ T.termDensityPos H z τ (0, 0)) ModularGroup.fdo volume := by
    have h := (hI.sub (hSint.const_mul c2)).const_mul c⁻¹
    refine IntegrableOn.congr_fun h (fun τ _ ↦ ?_) ModularGroup.isOpen_fdo.measurableSet
    simp only [Pi.sub_apply]
    have e : T.liftDensityPos H.hMu0 H.hMu1 lam z τ =
        c * T.termDensityPos H z τ (0, 0) + c2 * S τ :=
      T.liftDensityPos_eq_zero_add_tsum_unfoldGPos H z τ
    rw [e, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  unfold shkLiftPos
  rw [setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet
    (fun τ _ ↦ T.liftDensityPos_eq_zero_add_tsum_unfoldGPos H z τ),
    integral_add (hf0.const_mul c) (hSint.const_mul c2), integral_const_mul, integral_const_mul,
    integral_strip_eq_fdo_tsum hGm hper hfin]

end Assembly

/-! ## The `(0, 0)`-term -/

section ZeroZero

/-- At `a = 0` the exponent is a perfect square. -/
theorem pExpC_zero_n (u v x y : ℝ) (hv : v ≠ 0) (hy : y ≠ 0) (s : ℂ) (n : ℤ) :
    pExpC u v x y (T.kap * s) (((0 : ℤ) : ℂ) / T.kap) ((n : ℂ) / T.kap) =
      -(π * (y * n / T.kap + I * T.kap * s / (2 * π * y)) ^ 2 / v) := by
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hk := T.kap_ne_zero
  unfold pExpC
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

theorem xiC_zero_n (u v x y : ℝ) (hy : y ≠ 0) (s : ℂ) (n : ℤ) :
    xiC u v x y (T.kap * s) (((0 : ℤ) : ℂ) / T.kap) ((n : ℂ) / T.kap) / T.kap =
      x * n / T.t + s / (2 * π * y) := by
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hk := T.kap_ne_zero
  have ht : (T.t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr T.t_pos.ne'
  rw [← T.kap_sq]
  unfold xiC
  push_cast
  field_simp
  ring

/-- **The `(0, 0)`-term**:
`T^μ_{(0,0)} = e^{−π(iκs/(2πy))²/v} Σ_ρ Ŵ_μ(0, ρ, 0) θ_{t,ρ}(τ, s/(2πy))`. -/
theorem twTermDPos_zero_zero_eq {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ : ℤ) :
    T.twTermDPos μ τ z s (0, 0) =
      cexp (-(π * (I * T.kap * s / (2 * π * z.im)) ^ 2 / τ.im)) *
        ∑ ρ : ZMod (2 * T.t), T.what μ 0 ρ.val 0 *
          thetaIndex T.t ρ.val τ (s / (2 * π * z.im)) := by
  unfold twTermDPos
  dsimp only
  have h1 := T.pExpC_zero_n τ.re τ.im z.re z.im hτ.ne' z.im_pos.ne' s 0
  have h2 := T.xiC_zero_n τ.re τ.im z.re z.im z.im_pos.ne' s 0
  simp only [Int.cast_zero, mul_zero, zero_div, zero_add] at h1 h2 ⊢
  rw [h1, h2]

/-- **Scaling in `z`**: `s ↦ T_{(0,0)}(τ, z; s)` is `s ↦ T_{(0,0)}(τ, i; s / y)`. -/
theorem twTermDPos_zero_zero_scale {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (μ : ℤ) :
    (fun s ↦ T.twTermDPos μ τ z s (0, 0)) =
      fun s ↦ T.twTermDPos μ τ UpperHalfPlane.I (z.im⁻¹ * s) (0, 0) := by
  funext s
  rw [T.twTermDPos_zero_zero_eq hτ, T.twTermDPos_zero_zero_eq hτ]
  have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
  have e : ((z.im⁻¹ : ℝ) : ℂ) * s / (2 * π * ((UpperHalfPlane.I : ℍ).im : ℝ)) =
      s / (2 * π * z.im) := by
    simp only [UpperHalfPlane.I_im]
    push_cast
    field_simp
  have e2 : I * T.kap * (((z.im⁻¹ : ℝ) : ℂ) * s) / (2 * π * ((UpperHalfPlane.I : ℍ).im : ℝ)) =
      I * T.kap * s / (2 * π * z.im) := by
    simp only [UpperHalfPlane.I_im]
    push_cast
    field_simp
  rw [e, e2]

theorem twKerTermPos_zero_zero_scale {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) (μ : ℤ) :
    T.twKerTermPos lam μ τ z (0, 0) =
      (((z.im ^ lam)⁻¹ : ℝ) : ℂ) * T.twKerTermPos lam μ τ UpperHalfPlane.I (0, 0) := by
  unfold twKerTermPos
  rw [T.twTermDPos_zero_zero_scale hτ z μ]
  have h := congrFun (iteratedDeriv_comp_const_mul
    ((T.differentiable_twTermDPos hτ UpperHalfPlane.I μ (0, 0)).contDiff (n := lam))
    (((z.im⁻¹ : ℝ)) : ℂ)) 0
  rw [mul_zero] at h
  have e : (fun s : ℂ ↦ T.twTermDPos μ τ UpperHalfPlane.I (z.im⁻¹ * s) (0, 0)) =
      fun s ↦ T.twTermDPos μ τ UpperHalfPlane.I (((z.im⁻¹ : ℝ) : ℂ) * s) (0, 0) := rfl
  rw [e, h]
  push_cast
  rw [inv_pow]

theorem termDensityPos_zero_zero_scale (z τ : ℍ) :
    T.termDensityPos H z τ (0, 0) =
      (((z.im ^ lam)⁻¹ : ℝ) : ℂ) * T.termDensityPos H UpperHalfPlane.I τ (0, 0) := by
  have hτ : 0 < (τ : ℂ).im := τ.im_pos
  unfold termDensityPos
  rw [T.twKerTermPos_zero_zero_scale hτ z lam 0, T.twKerTermPos_zero_zero_scale hτ z lam 1]
  simp only [map_mul, Complex.conj_ofReal]
  ring

theorem termDensityPos_zero_zero_eq_zero_of_one_lt {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hD1 : 1 < D) (z τ : ℍ) :
    (kdDPos D hD (by omega)).termDensityPos H z τ (0, 0) = 0 := by
  have hk : ∀ (μ : ℤ) (w : ℂ),
      (kdDPos D hD (by omega)).twKerTermPos lam μ w z (0, 0) = 0 := fun μ w ↦ by
    unfold twKerTermPos
    have h : (fun s ↦ (kdDPos D hD (by omega)).twTermDPos μ w z s (0, 0)) = fun _ ↦ 0 :=
      funext fun s ↦ kdDPos_twTermDPos_zero_zero hD hD1 μ w z s
    rw [h, iteratedDeriv_const]
    simp
  simp [termDensityPos, hk]

end ZeroZero

end TauTrack.ShimuraKohnen.TwistPosAllD.KDatumPos
