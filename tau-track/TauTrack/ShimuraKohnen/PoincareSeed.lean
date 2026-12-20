module

public import TauTrack.ShimuraKohnen.PoincareUnfold

/-!
# Round 15, phase A: Jacobi Poincaré series of weight 10, index 1, from any seed

The round-13 construction of `P^J` (`PoincareJacobi`, `PoincareExpansion`, `PoincareUnfold`)
used only five properties of its seed `e(τ)θ(2z, 2τ)`. Here they are the fields of a structure
`JSeed`, and the whole construction is redone for any seed:

* `add_int` (period `1` in `τ`), `elliptic` (the index-`1` elliptic law), `diff` (joint
  holomorphy on `ℍ × ℂ`), and
* `bound`: `|f(τ, z)| ≤ e^{2πy²/v} e^{−πv} (1 + 2/(πv))`, which holds for the seed at `(n, r)`
  whenever `4n − r² ≥ 3` (`PoincareSeedN`).

**Contents.** `pjSeriesG sd = Σ_{(c, d) = 1} f|_{10,1}γ_{(c,d)}`; `jslash_pjSeriesG`,
`pjSeries_ellipticG`; `norm_jslash_seed_leG` (the factor `e^{−πv'}` in place of `e^{−3πv'/2}`),
`exists_majorantG`, `tendstoLocallyUniformlyOn_pjSeriesG`; `differentiableAt_pjSeriesG`
(Osgood); `pjFun_modularG`, `pjFun_ellipticG`, `pjFun_holoG`; `betaDecayG`,
`norm_pjSeries_le_decayG`; the expansion `hasSum_coefJ_pjFunG` and the cusp condition
`coefJ_pjFun_eq_zeroG` (`c(n, r) = 0` for `4n − r² ≤ 0`); **`pjJacobiG sd : JacobiForm 10 1`** and
its plus form **`pjPlusG sd ∈ S⁺_{19/2}`**; the fibre unfolding `hasSum_fib_pjFunG`.

The proofs are those of round 13 with the seed as a parameter; only the term bound changes.

No named inputs. No novelty is claimed.

**Links reached.** Eichler–Zagier's Poincaré series `P_{(n,r)}` for every `(n, r)` with
`4n − r² ≥ 3` (Thm. 2.3) come out of one construction; the absence check for Poincaré series is in
`PoincareFour` (8 Dec 2026).

Sources: Eichler–Zagier, *The theory of Jacobi forms* (1985), §§1–2 `[memory]`;
Gross–Kohnen–Zagier, *Math. Ann.* 278 (1987), §II.2 `[memory]`.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Real MatrixGroups ComplexConjugate Interval

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel (jden jmob JLaw jden_ne_zero im_jmob im_jmob_pos jden_mul jmob_mul
  index_cocycle det_SL2 det_SL2_complex)

/-- **A seed** for a Jacobi Poincaré series of weight `10` and index `1`: a function on
`ℍ × ℂ` with period `1` in `τ`, the index-`1` elliptic law, joint holomorphy and the Gaussian
bound `|f(τ, z)| ≤ e^{2πy²/v} e^{−πv} (1 + 2/(πv))`. -/
structure JSeed where
  /-- The seed function. -/
  f : ℂ → ℂ → ℂ
  add_int : ∀ (τ z : ℂ) (m : ℤ), f (τ + m) z = f τ z
  elliptic : ∀ (l n : ℤ) (τ z : ℂ),
    f τ (z + l * τ + n) = cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * f τ z
  diff : ∀ p : ℂ × ℂ, 0 < p.1.im → DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ f q.1 q.2) p
  bound : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ, ‖f τ z‖ ≤
    Real.exp (2 * π * z.im ^ 2 / τ.im) * (Real.exp (-(π * τ.im)) * (1 + 2 / (π * τ.im)))

section Series

open TauTrack.RankinSelberg (Pairs pairLift pairLift_row)

variable (sd : JSeed)

/-- The term `f|_{10,1} γ_v` at the coprime pair `v`, `γ_v = pairLift v`. -/
noncomputable def pjTermG (v : Pairs) (τ z : ℂ) : ℂ := jslash (pairLift v) sd.f τ z

/-- **The Jacobi Poincaré series** `P^J(τ, z) = Σ_{(c, d) = 1} (f|_{10,1} γ_{(c,d)})(τ, z)`
for a seed `f`. -/
noncomputable def pjSeriesG (τ z : ℂ) : ℂ := ∑' v : Pairs, (pjTermG sd) v τ z

/-- **The modular law of `P^J`**: `P^J|_{10,1} γ = P^J` for every `γ ∈ SL₂(ℤ)`. -/
theorem jslash_pjSeriesG (h : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jslash h (pjSeriesG sd) τ z = (pjSeriesG sd) τ z := by
  have e1 : jslash h (pjSeriesG sd) τ z = ∑' v, jslash h ((pjTermG sd) v) τ z :=
    jslash_tsum h (pjTermG sd) τ z
  have e2 := (pairsEquiv h).tsum_eq (fun v ↦ (pjTermG sd) v τ z)
  rw [e1, pjSeriesG, ← e2]
  refine tsum_congr fun v ↦ ?_
  change jslash h (jslash (pairLift v) sd.f) τ z = jslash (pairLift (pairsEquiv h v)) sd.f τ z
  rw [jslash_mul _ _ _ hτ]
  exact jslash_eq_of_row (row_pairLift_mul v h) sd.add_int hτ z

/-- **The elliptic law of `P^J`**, term by term. -/
theorem pjSeries_ellipticG (l n : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    pjSeriesG sd τ (z + l * τ + n) =
      cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * pjSeriesG sd τ z := by
  rw [pjSeriesG, pjSeriesG, ← tsum_mul_left]
  exact tsum_congr fun v ↦ jslash_elliptic _ sd.elliptic l n hτ z


end Series

section TermBound

variable (sd : JSeed)

/-- **The term bound**: `|S|γ (τ, z)| ≤ e^{2πy²/v} |j|^{−10} e^{−πv'} (1 + 2/(πv'))`,
`v' = Im γτ = v/|j|²`. -/
theorem norm_jslash_seed_leG (g : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    ‖jslash g sd.f τ z‖ ≤ Real.exp (2 * π * z.im ^ 2 / τ.im) * ‖jden g τ‖ ^ (-10 : ℤ) *
      (Real.exp (-(π * (jmob g τ).im)) * (1 + 2 / (π * (jmob g τ).im))) := by
  have hw := im_jmob_pos g hτ
  have hs := sd.bound _ hw (z / jden g τ)
  have hexp : ‖cexp (-(2 * π * I * ((g 1 0 : ℂ) * z ^ 2 / jden g τ)))‖ =
      Real.exp (2 * π * ((g 1 0 : ℂ) * z ^ 2 / jden g τ).im) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  have hid := im_index_add g hτ z
  rw [jslash, norm_mul, norm_mul, norm_zpow, hexp]
  calc ‖jden g τ‖ ^ (-10 : ℤ) * Real.exp (2 * π * ((g 1 0 : ℂ) * z ^ 2 / jden g τ).im) *
        ‖sd.f (jmob g τ) (z / jden g τ)‖
      ≤ ‖jden g τ‖ ^ (-10 : ℤ) * Real.exp (2 * π * ((g 1 0 : ℂ) * z ^ 2 / jden g τ).im) *
        (Real.exp (2 * π * (z / jden g τ).im ^ 2 / (jmob g τ).im) *
          (Real.exp (-(π * (jmob g τ).im)) * (1 + 2 / (π * (jmob g τ).im)))) := by gcongr
    _ = ‖jden g τ‖ ^ (-10 : ℤ) * (Real.exp (2 * π * ((g 1 0 : ℂ) * z ^ 2 / jden g τ).im) *
          Real.exp (2 * π * (z / jden g τ).im ^ 2 / (jmob g τ).im)) *
        (Real.exp (-(π * (jmob g τ).im)) * (1 + 2 / (π * (jmob g τ).im))) := by ring
    _ = _ := by
        rw [← Real.exp_add]
        have e1 : 2 * π * ((g 1 0 : ℂ) * z ^ 2 / jden g τ).im +
            2 * π * (z / jden g τ).im ^ 2 / (jmob g τ).im = 2 * π * z.im ^ 2 / τ.im := by
          linear_combination (2 * π) * hid
        rw [e1]
        ring


/-- The coarse form: `|f|γ (τ, z)| ≤ e^{2πy²/v} (|j|^{−10} + (2/(πv)) |j|^{−8})`. -/
theorem norm_jslash_seed_le_coarseG (g : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    ‖jslash g sd.f τ z‖ ≤ Real.exp (2 * π * z.im ^ 2 / τ.im) *
      (‖jden g τ‖ ^ (-10 : ℤ) + 2 / (π * τ.im) * ‖jden g τ‖ ^ (-8 : ℤ)) := by
  have hw := im_jmob_pos g hτ
  have hj := jden_ne_zero g hτ
  have hjn : 0 < ‖jden g τ‖ := norm_pos_iff.mpr hj
  refine ((norm_jslash_seed_leG sd) g hτ z).trans ?_
  rw [mul_assoc]
  gcongr
  have h1 : Real.exp (-(π * (jmob g τ).im)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hv' : (jmob g τ).im = τ.im / ‖jden g τ‖ ^ 2 := by
    rw [im_jmob, Complex.normSq_eq_norm_sq]
  have e : ‖jden g τ‖ ^ (-10 : ℤ) * (1 + 2 / (π * (jmob g τ).im)) =
      ‖jden g τ‖ ^ (-10 : ℤ) + 2 / (π * τ.im) * ‖jden g τ‖ ^ (-8 : ℤ) := by
    rw [hv', mul_add, mul_one]
    congr 1
    have : ‖jden g τ‖ ^ (-8 : ℤ) = ‖jden g τ‖ ^ (-10 : ℤ) * ‖jden g τ‖ ^ 2 := by
      rw [← zpow_natCast, ← zpow_add₀ hjn.ne']
      norm_num
    rw [this]
    field_simp
  calc ‖jden g τ‖ ^ (-10 : ℤ) *
        (Real.exp (-(π * (jmob g τ).im)) * (1 + 2 / (π * (jmob g τ).im)))
      ≤ ‖jden g τ‖ ^ (-10 : ℤ) * (1 * (1 + 2 / (π * (jmob g τ).im))) := by gcongr
    _ = _ := by rw [one_mul, e]


end TermBound

section Convergence

open TauTrack.RankinSelberg (Pairs pairLift pairLift_row)

variable (sd : JSeed)

/-- **The majorant on compacta (p1).** On a compact `K ⊆ ℍ × ℂ`, with `|Re τ| ≤ A`, `Im τ ≥ B`,
`|Im z| ≤ Y`, the term at `v = (c, d)` is at most
`e^{2πY²/B} (r^{−10} ‖v‖^{−10} + (2/(πB)) r^{−8} ‖v‖^{−8})` (Mathlib's `r`, the Eisenstein
majorant), which is summable over `ℤ²` (`summable_one_div_norm_rpow`). -/
theorem exists_majorantG {K : Set (ℂ × ℂ)} (hK : IsCompact K) (hKU : K ⊆ jDom) :
    ∃ u : Pairs → ℝ, Summable u ∧ ∀ v : Pairs, ∀ p ∈ K, ‖(pjTermG sd) v p.1 p.2‖ ≤ u v := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, summable_zero, fun _ _ h ↦ h.elim⟩
  obtain ⟨p₀, hp₀, hmin⟩ :=
    hK.exists_isMinOn hne (continuous_im.comp continuous_fst).continuousOn
  set B := p₀.1.im
  have hB : 0 < B := hKU hp₀
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn
    (f := fun p : ℂ × ℂ ↦ p.1.re) (continuous_re.comp continuous_fst).continuousOn
  obtain ⟨Y, hY⟩ := hK.exists_bound_of_continuousOn
    (f := fun p : ℂ × ℂ ↦ p.2.im) (continuous_im.comp continuous_snd).continuousOn
  set r := EisensteinSeries.r ⟨⟨A, B⟩, hB⟩
  set E := Real.exp (2 * π * Y ^ 2 / B)
  have h10 := (EisensteinSeries.summable_one_div_norm_rpow
    (by norm_num : (2 : ℝ) < 10)).subtype (· ∈ EisensteinSeries.gammaSet 1 1 0)
  have h8 := (EisensteinSeries.summable_one_div_norm_rpow
    (by norm_num : (2 : ℝ) < 8)).subtype (· ∈ EisensteinSeries.gammaSet 1 1 0)
  refine ⟨fun v ↦ E * (r ^ (-(10 : ℝ)) * ‖(v : Fin 2 → ℤ)‖ ^ (-(10 : ℝ)) +
    2 / (π * B) * (r ^ (-(8 : ℝ)) * ‖(v : Fin 2 → ℤ)‖ ^ (-(8 : ℝ)))), ?_, ?_⟩
  · exact ((h10.mul_left _).add ((h8.mul_left _).mul_left _)).mul_left E
  intro v p hp
  have hτ : 0 < p.1.im := hKU hp
  have hBτ : B ≤ p.1.im := isMinOn_iff.mp hmin p hp
  refine ((norm_jslash_seed_le_coarseG sd) _ hτ p.2).trans ?_
  have hexp : Real.exp (2 * π * p.2.im ^ 2 / p.1.im) ≤ E := by
    apply Real.exp_le_exp.mpr
    have hy : p.2.im ^ 2 ≤ Y ^ 2 := by
      have := hY p hp
      rw [Real.norm_eq_abs] at this
      nlinarith [abs_nonneg p.2.im, sq_abs p.2.im]
    have h1 : 2 * π * p.2.im ^ 2 / p.1.im ≤ 2 * π * Y ^ 2 / p.1.im := by gcongr
    have h2 : 2 * π * Y ^ 2 / p.1.im ≤ 2 * π * Y ^ 2 / B := by gcongr
    linarith
  set zH : UpperHalfPlane := ⟨p.1, hτ⟩
  have hz : zH ∈ UpperHalfPlane.verticalStrip A B := by
    refine ⟨?_, hBτ⟩
    have := hA p hp
    rwa [Real.norm_eq_abs] at this
  have b10 := EisensteinSeries.summand_bound_of_mem_verticalStrip (k := 10) (by norm_num)
    (v : Fin 2 → ℤ) hB hz
  have b8 := EisensteinSeries.summand_bound_of_mem_verticalStrip (k := 8) (by norm_num)
    (v : Fin 2 → ℤ) hB hz
  have hj : (((v : Fin 2 → ℤ) 0 : ℂ) * (zH : ℂ) + ((v : Fin 2 → ℤ) 1 : ℂ)) =
      jden (pairLift v) p.1 := by rw [jden_pairLift]
  rw [hj] at b10 b8
  have z10 : ‖jden (pairLift v) p.1‖ ^ (-10 : ℤ) = ‖jden (pairLift v) p.1‖ ^ (-(10 : ℝ)) := by
    rw [← Real.rpow_intCast]; norm_num
  have z8 : ‖jden (pairLift v) p.1‖ ^ (-8 : ℤ) = ‖jden (pairLift v) p.1‖ ^ (-(8 : ℝ)) := by
    rw [← Real.rpow_intCast]; norm_num
  have hBi : 2 / (π * p.1.im) ≤ 2 / (π * B) := by gcongr
  rw [z10, z8]
  change _ ≤ E * (r ^ (-(10 : ℝ)) * ‖(v : Fin 2 → ℤ)‖ ^ (-(10 : ℝ)) +
    2 / (π * B) * (r ^ (-(8 : ℝ)) * ‖(v : Fin 2 → ℤ)‖ ^ (-(8 : ℝ))))
  gcongr

theorem summable_pjTermG {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun v : Pairs ↦ (pjTermG sd) v τ z := by
  obtain ⟨u, hu, hb⟩ := (exists_majorantG sd) (isCompact_singleton (x := (τ, z)))
    (by simpa [jDom] using hτ)
  exact Summable.of_norm_bounded hu fun v ↦ hb v (τ, z) rfl

/-- **(p1)** The partial sums of `P^J` converge locally uniformly on `ℍ × ℂ`. -/
theorem tendstoLocallyUniformlyOn_pjSeriesG :
    TendstoLocallyUniformlyOn
      (fun t : Finset Pairs ↦ fun p : ℂ × ℂ ↦ ∑ v ∈ t, pjTermG sd v p.1 p.2)
      (fun p ↦ (pjSeriesG sd) p.1 p.2) atTop jDom := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_jDom]
  intro K hKU hK
  obtain ⟨u, hu, hb⟩ := (exists_majorantG sd) hK hKU
  exact tendstoUniformlyOn_tsum hu fun v p hp ↦ hb v p hp


end Convergence

section Holomorphy

open TauTrack.RankinSelberg (Pairs pairLift pairLift_row)

variable (sd : JSeed)

theorem differentiableAt_jslash_seedG (g : SL(2, ℤ)) {p : ℂ × ℂ} (hp : 0 < p.1.im) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ jslash g sd.f q.1 q.2) p := by
  have hj : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ jden g q.1) p :=
    (differentiableAt_fst.const_mul _).add_const _
  have hj0 : jden g p.1 ≠ 0 := jden_ne_zero g hp
  have hjz : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ jden g q.1 ^ (-10 : ℤ)) p :=
    hj.zpow (Or.inl hj0)
  have hnum : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ (g 0 0 : ℂ) * q.1 + g 0 1) p :=
    (differentiableAt_fst.const_mul _).add_const _
  have hjinv : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ (jden g q.1)⁻¹) p := hj.fun_inv hj0
  have hm : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ jmob g q.1) p := by
    have e : (fun q : ℂ × ℂ ↦ jmob g q.1) =
        fun q ↦ ((g 0 0 : ℂ) * q.1 + g 0 1) * (jden g q.1)⁻¹ :=
      funext fun q ↦ div_eq_mul_inv _ _
    rw [e]
    exact hnum.mul hjinv
  have hzj : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ q.2 / jden g q.1) p := by
    have e : (fun q : ℂ × ℂ ↦ q.2 / jden g q.1) = fun q ↦ q.2 * (jden g q.1)⁻¹ :=
      funext fun q ↦ div_eq_mul_inv _ _
    rw [e]
    exact differentiableAt_snd.mul hjinv
  have he : DifferentiableAt ℂ
      (fun q : ℂ × ℂ ↦ cexp (-(2 * π * I * ((g 1 0 : ℂ) * q.2 ^ 2 / jden g q.1)))) p := by
    have e : (fun q : ℂ × ℂ ↦ cexp (-(2 * π * I * ((g 1 0 : ℂ) * q.2 ^ 2 / jden g q.1)))) =
        fun q ↦ cexp (-(2 * π * I * ((g 1 0 : ℂ) * q.2 ^ 2 * (jden g q.1)⁻¹))) :=
      funext fun q ↦ by rw [div_eq_mul_inv]
    rw [e]
    exact ((((differentiableAt_snd.pow 2).const_mul _).mul hjinv).const_mul _).neg.cexp
  have hs : DifferentiableAt ℂ ((fun x : ℂ × ℂ ↦ sd.f x.1 x.2) ∘
      (fun q : ℂ × ℂ ↦ (jmob g q.1, q.2 / jden g q.1))) p :=
    (sd.diff (jmob g p.1, p.2 / jden g p.1) (im_jmob_pos g hp)).comp p
      (hm.prodMk hzj)
  exact (hjz.mul he).mul hs

theorem continuousOn_pjSeriesG : ContinuousOn (fun p : ℂ × ℂ ↦ (pjSeriesG sd) p.1 p.2) jDom := by
  refine (tendstoLocallyUniformlyOn_pjSeriesG sd).continuousOn (Frequently.of_forall fun t ↦ ?_)
  refine continuousOn_finsetSum _ fun v _ ↦ fun p hp ↦ ?_
  exact ((differentiableAt_jslash_seedG sd) (pairLift v) hp).continuousAt.continuousWithinAt

theorem differentiableAt_pjTerm_fstG (v : Pairs) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    DifferentiableAt ℂ (fun τ' ↦ (pjTermG sd) v τ' z) τ := by
  have hpair : DifferentiableAt ℂ (fun x : ℂ ↦ (x, z)) τ :=
    differentiableAt_id.prodMk (differentiableAt_const z)
  have h := (differentiableAt_jslash_seedG sd) (pairLift v) (p := (τ, z)) hτ
  exact h.comp τ hpair

theorem differentiableAt_pjTerm_sndG (v : Pairs) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    DifferentiableAt ℂ (fun z' ↦ (pjTermG sd) v τ z') z := by
  have hpair : DifferentiableAt ℂ (fun x : ℂ ↦ (τ, x)) z :=
    (differentiableAt_const τ).prodMk differentiableAt_id
  have h := (differentiableAt_jslash_seedG sd) (pairLift v) (p := (τ, z)) hτ
  exact h.comp z hpair

/-- `P^J` is holomorphic in `τ`. -/
theorem differentiableAt_pjSeries_fstG {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    DifferentiableAt ℂ (fun τ' ↦ (pjSeriesG sd) τ' z) τ := by
  set U : Set ℂ := {τ' | 0 < τ'.im}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_im
  have hmaps : MapsTo (fun τ' : ℂ ↦ (τ', z)) U jDom := fun _ h ↦ h
  have hT := (tendstoLocallyUniformlyOn_pjSeriesG sd).comp (fun τ' : ℂ ↦ (τ', z)) hmaps
    (continuous_id.prodMk continuous_const).continuousOn
  have hd :
      DifferentiableOn ℂ ((fun p : ℂ × ℂ ↦ pjSeriesG sd p.1 p.2) ∘ fun τ' : ℂ ↦ (τ', z)) U := by
    refine hT.differentiableOn (Eventually.of_forall fun t ↦ ?_) hU
    intro τ' hτ'
    have : DifferentiableAt ℂ (fun τ'' : ℂ ↦ ∑ v ∈ t, (pjTermG sd) v τ'' z) τ' :=
      DifferentiableAt.fun_sum fun v _ ↦ (differentiableAt_pjTerm_fstG sd) v hτ' z
    exact this.differentiableWithinAt
  exact hd.differentiableAt (hU.mem_nhds hτ)

/-- `P^J` is holomorphic in `z`. -/
theorem differentiableAt_pjSeries_sndG {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    DifferentiableAt ℂ (fun z' ↦ (pjSeriesG sd) τ z') z := by
  have hmaps : MapsTo (fun z' : ℂ ↦ (τ, z')) univ jDom := fun _ _ ↦ hτ
  have hT := (tendstoLocallyUniformlyOn_pjSeriesG sd).comp (fun z' : ℂ ↦ (τ, z')) hmaps
    (continuous_const.prodMk continuous_id).continuousOn
  have hd : DifferentiableOn ℂ ((fun p : ℂ × ℂ ↦ (pjSeriesG sd) p.1 p.2) ∘ fun z' : ℂ ↦ (τ, z'))
      univ := by
    refine hT.differentiableOn (Eventually.of_forall fun t ↦ ?_) isOpen_univ
    intro z' _
    have : DifferentiableAt ℂ (fun z'' : ℂ ↦ ∑ v ∈ t, (pjTermG sd) v τ z'') z' :=
      DifferentiableAt.fun_sum fun v _ ↦ (differentiableAt_pjTerm_sndG sd) v hτ z'
    exact this.differentiableWithinAt
  exact hd.differentiableAt (isOpen_univ.mem_nhds (mem_univ z))

/-- **(p2) `P^J` is holomorphic on `ℍ × ℂ`**: continuous and separately holomorphic, so jointly
holomorphic by Osgood's lemma (TauCeti, `ContinuousOn.analyticOnNhd_of_differentiableAt_update`). -/
theorem differentiableAt_pjSeriesG {p : ℂ × ℂ} (hp : 0 < p.1.im) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ (pjSeriesG sd) q.1 q.2) p := by
  set F : (Fin 2 → ℂ) → ℂ := fun w ↦ (pjSeriesG sd) (w 0) (w 1) with hFdef
  set S : Set (Fin 2 → ℂ) := {w | 0 < (w 0).im} with hSdef
  have hS : IsOpen S := isOpen_lt continuous_const (continuous_im.comp (continuous_apply 0))
  have hcont : Continuous fun w : Fin 2 → ℂ ↦ (w 0, w 1) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  have hc0 : ContinuousOn ((fun p : ℂ × ℂ ↦ pjSeriesG sd p.1 p.2) ∘ fun w : Fin 2 → ℂ ↦ (w 0, w 1))
      S := (continuousOn_pjSeriesG sd).comp hcont.continuousOn fun w hw ↦ hw
  have hc : ContinuousOn F S := hc0
  have hd : ∀ y ∈ S, ∀ i, DifferentiableAt ℂ (fun x ↦ F (Function.update y i x)) (y i) := by
    intro y hy i
    have hy' : 0 < (y 0).im := hy
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · have e : (fun x ↦ F (Function.update y 0 x)) = fun x ↦ (pjSeriesG sd) x (y 1) := by
        funext x
        simp only [hFdef, Function.update_self]
        rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      rw [e]
      exact (differentiableAt_pjSeries_fstG sd) hy' (y 1)
    · have e : (fun x ↦ F (Function.update y 1 x)) = fun x ↦ (pjSeriesG sd) (y 0) x := by
        funext x
        simp only [hFdef, Function.update_self]
        rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      rw [e]
      exact (differentiableAt_pjSeries_sndG sd) hy' (y 1)
  have han := hc.analyticOnNhd_of_differentiableAt_update hS hd
  set L := (ContinuousLinearEquiv.finTwoArrow ℂ ℂ).symm
  have hLp : L p ∈ S := by
    show 0 < (L p 0).im
    simpa [L] using hp
  have hF : DifferentiableAt ℂ F (L p) := (han _ hLp).differentiableAt
  have hcomp : DifferentiableAt ℂ (F ∘ L) p := hF.comp p L.differentiableAt
  have e : F ∘ L = fun q : ℂ × ℂ ↦ (pjSeriesG sd) q.1 q.2 := by
    funext q
    simp [hFdef, L]
  rwa [e] at hcomp


end Holomorphy

section Fields

variable (sd : JSeed)

/-- `P^J` on `ℍ × ℂ`, extended by `0` off it (the `JacobiForm` structure asks for the elliptic law
at every `τ`). -/
noncomputable def pjFunG (τ z : ℂ) : ℂ := if 0 < τ.im then (pjSeriesG sd) τ z else 0

theorem pjFun_of_posG {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) : (pjFunG sd) τ z = (pjSeriesG sd) τ z := by
  simp [pjFunG, hτ]

/-- The modular law of `P^J` at every `γ`, in the form of `Siegel.JLaw`. -/
theorem jLaw_pjSeriesG (g : SL(2, ℤ)) : JLaw 10 1 (pjSeriesG sd) g := by
  intro τ hτ z
  have h := (jslash_pjSeriesG sd) g hτ z
  have hj := jden_ne_zero g hτ
  rw [jslash] at h
  rw [← h]
  have e1 : jden g τ ^ (10 : ℤ) * jden g τ ^ (-10 : ℤ) = 1 := by
    rw [← zpow_add₀ hj]; norm_num
  have e2 : cexp (2 * π * I * ((1 : ℤ) : ℂ) * ((g 1 0 : ℂ) * z ^ 2 / jden g τ)) *
      cexp (-(2 * π * I * ((g 1 0 : ℂ) * z ^ 2 / jden g τ))) = 1 := by
    rw [← Complex.exp_add]
    simp
  calc (pjSeriesG sd) (jmob g τ) (z / jden g τ)
      = (jden g τ ^ (10 : ℤ) * jden g τ ^ (-10 : ℤ)) *
        (cexp (2 * π * I * ((1 : ℤ) : ℂ) * ((g 1 0 : ℂ) * z ^ 2 / jden g τ)) *
          cexp (-(2 * π * I * ((g 1 0 : ℂ) * z ^ 2 / jden g τ)))) *
        (pjSeriesG sd) (jmob g τ) (z / jden g τ) := by rw [e1, e2]; ring
    _ = _ := by ring

/-- **The field `modular`.** -/
theorem pjFun_modularG (p q r s : ℤ) (h : p * s - q * r = 1) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (pjFunG sd) ((p * τ + q) / (r * τ + s)) (z / (r * τ + s)) =
      ((r : ℂ) * τ + s) ^ (10 : ℤ) *
        cexp (2 * π * I * ((1 : ℤ) : ℂ) * (r * z ^ 2 / (r * τ + s))) * (pjFunG sd) τ z := by
  let g : SL(2, ℤ) := ⟨!![p, q; r, s], by rw [Matrix.det_fin_two_of]; exact h⟩
  have hm : jmob g τ = (p * τ + q) / (r * τ + s) := by simp [jmob, jden, g]
  have hd : jden g τ = r * τ + s := by simp [jden, g]
  have hpos : 0 < ((p * τ + q) / (r * τ + s)).im := hm ▸ im_jmob_pos g hτ
  have hL := (jLaw_pjSeriesG sd) g τ hτ z
  rw [hm, hd] at hL
  rw [(pjFun_of_posG sd) hpos, (pjFun_of_posG sd) hτ, hL]
  simp [g]

/-- **The field `elliptic`.** -/
theorem pjFun_ellipticG (l n : ℤ) (τ z : ℂ) :
    (pjFunG sd) τ (z + l * τ + n) =
      cexp (-(2 * π * I * ((1 : ℤ) : ℂ) * (l ^ 2 * τ + 2 * l * z))) * (pjFunG sd) τ z := by
  by_cases hτ : 0 < τ.im
  · rw [(pjFun_of_posG sd) hτ, (pjFun_of_posG sd) hτ, (pjSeries_ellipticG sd) l n hτ z]
    simp
  · simp [pjFunG, hτ]

/-- **The field `holo`.** -/
theorem pjFun_holoG (p : ℂ × ℂ) (hp : 0 < p.1.im) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ (pjFunG sd) q.1 q.2) p := by
  refine ((differentiableAt_pjSeriesG sd) hp).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_jDom.mem_nhds hp] with q hq
  exact (pjFun_of_posG sd) hq q.2

/-- `P^J(τ + 1, z) = P^J(τ, z)`. -/
theorem pjSeries_add_oneG {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    pjSeriesG sd (τ + 1) z = pjSeriesG sd τ z := by
  have h := (jLaw_pjSeriesG sd) ModularGroup.T τ hτ z
  have e1 : jmob ModularGroup.T τ = τ + 1 := by simp [jmob, jden, ModularGroup.coe_T]
  have e2 : jden ModularGroup.T τ = 1 := by simp [jden, ModularGroup.coe_T]
  rw [e1, e2, div_one] at h
  rw [h]
  simp [ModularGroup.coe_T]

/-- `P^J(τ, z + 1) = P^J(τ, z)`. -/
theorem pjSeries_add_one_rightG {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (pjSeriesG sd) τ (z + 1) = (pjSeriesG sd) τ z := by
  have h := (pjSeries_ellipticG sd) 0 1 hτ z
  simpa using h


end Fields

section Decay

open TauTrack.RankinSelberg (Pairs pairLift pairLift_row isCoprime_pair)


/-- The decaying factor `β(t) = e^{−3πt/2}(1 + 2/(πt)) + (t^{−2} + 2/(πt)) r^{−8}`. -/
noncomputable def betaDecayG (t : ℝ) : ℝ :=
  Real.exp (-(π * t)) * (1 + 2 / (π * t)) + (t⁻¹ ^ 2 + 2 / (π * t)) * rOne ^ (-(8 : ℝ))

theorem tendsto_betaDecayG : Tendsto betaDecayG atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-(π * t))) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < π))
    simpa [Function.comp_def] using this
  have h2 : Tendsto (fun t : ℝ ↦ 2 / (π * t)) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop Real.pi_pos)).const_mul 2
    simpa [Function.comp_def, div_eq_mul_inv] using this
  have h3 : Tendsto (fun t : ℝ ↦ t⁻¹ ^ 2) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0)).pow 2
    simpa using this
  have key : Tendsto (fun t : ℝ ↦ Real.exp (-(π * t)) * (1 + 2 / (π * t)) +
      (t⁻¹ ^ 2 + 2 / (π * t)) * rOne ^ (-(8 : ℝ))) atTop
      (𝓝 (0 * (1 + 0) + (0 + 0) * rOne ^ (-(8 : ℝ)))) :=
    (h1.mul (h2.const_add 1)).add ((h3.add h2).mul_const _)
  rw [show (0 : ℝ) * (1 + 0) + (0 + 0) * rOne ^ (-(8 : ℝ)) = 0 by ring] at key
  exact key

theorem betaDecay_nonnegG {t : ℝ} (ht : 0 < t) : 0 ≤ betaDecayG t := by
  unfold betaDecayG
  have := rOne_pos
  positivity


variable (sd : JSeed)


/-- **The decay bound on a term**: for `|Re τ| ≤ 1`, `Im τ ≥ 1`,
`|f|γ_v (τ, z)| ≤ e^{2πy²/v} β(v) ‖v‖^{−8}`. -/
theorem norm_pjTerm_le_decayG (v : Pairs) {τ : ℂ} (hu : |τ.re| ≤ 1) (hv : 1 ≤ τ.im) (z : ℂ) :
    ‖(pjTermG sd) v τ z‖ ≤ Real.exp (2 * π * z.im ^ 2 / τ.im) *
      (betaDecayG τ.im * ‖(v : Fin 2 → ℤ)‖ ^ (-(8 : ℝ))) := by
  have hτ : 0 < τ.im := by linarith
  have hπ := Real.pi_pos
  set x : Fin 2 → ℤ := (v : Fin 2 → ℤ)
  have hjv := jden_pairLift v τ
  by_cases hc : x 0 = 0
  · -- `c = 0`, `d = ±1`
    have hcop := isCoprime_pair v
    have hd : x 1 = 1 ∨ x 1 = -1 := by
      have : IsCoprime (0 : ℤ) (x 1) := by rw [← hc]; exact hcop
      exact Int.isUnit_iff.mp (isCoprime_zero_left.mp this)
    have hj1 : ‖jden (pairLift v) τ‖ = 1 := by
      rw [hjv]
      change ‖((x 0 : ℤ) : ℂ) * τ + ((x 1 : ℤ) : ℂ)‖ = 1
      rcases hd with h | h <;> simp [hc, h]
    have hx1 : ‖x‖ = 1 := by
      rw [EisensteinSeries.norm_eq_max_natAbs, hc]
      rcases hd with h | h <;> simp [h]
    have hw : (jmob (pairLift v) τ).im = τ.im := by
      rw [im_jmob, Complex.normSq_eq_norm_sq, hj1]
      simp
    refine ((norm_jslash_seed_leG sd) _ hτ z).trans ?_
    rw [hj1, hw, hx1, Real.one_rpow, mul_one, one_zpow, mul_one]
    gcongr
    unfold betaDecayG
    have := rOne_pos
    have : 0 ≤ (τ.im⁻¹ ^ 2 + 2 / (π * τ.im)) * rOne ^ (-(8 : ℝ)) := by positivity
    linarith
  · -- `c ≠ 0`: `|j| ≥ v`
    have hj : jden (pairLift v) τ ≠ 0 := jden_ne_zero _ hτ
    have hjn : 0 < ‖jden (pairLift v) τ‖ := norm_pos_iff.mpr hj
    have hjge : τ.im ≤ ‖jden (pairLift v) τ‖ := by
      have him : (jden (pairLift v) τ).im = (x 0 : ℝ) * τ.im := by
        rw [hjv]; simp [x]
      have hc1 : (1 : ℝ) ≤ |(x 0 : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hc
      calc τ.im ≤ |(x 0 : ℝ)| * τ.im := le_mul_of_one_le_left hτ.le hc1
        _ = |(jden (pairLift v) τ).im| := by rw [him, abs_mul, abs_of_pos hτ]
        _ ≤ ‖jden (pairLift v) τ‖ := Complex.abs_im_le_norm _
    set zH : UpperHalfPlane := ⟨τ, hτ⟩
    have hz : zH ∈ UpperHalfPlane.verticalStrip 1 1 := ⟨hu, hv⟩
    have b8 := EisensteinSeries.summand_bound_of_mem_verticalStrip (k := 8) (by norm_num) x
      one_pos hz
    have hj' : ((x 0 : ℂ) * (zH : ℂ) + (x 1 : ℂ)) = jden (pairLift v) τ := by rw [hjv]
    rw [hj'] at b8
    refine ((norm_jslash_seed_le_coarseG sd) _ hτ z).trans ?_
    gcongr
    have z10 : ‖jden (pairLift v) τ‖ ^ (-10 : ℤ) =
        ‖jden (pairLift v) τ‖⁻¹ ^ 2 * ‖jden (pairLift v) τ‖ ^ (-(8 : ℝ)) := by
      rw [← Real.rpow_intCast, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hjn.le,
        ← Real.rpow_add hjn]
      norm_num
    have z8 : ‖jden (pairLift v) τ‖ ^ (-8 : ℤ) = ‖jden (pairLift v) τ‖ ^ (-(8 : ℝ)) := by
      rw [← Real.rpow_intCast]; norm_num
    have hinv : ‖jden (pairLift v) τ‖⁻¹ ^ 2 ≤ τ.im⁻¹ ^ 2 := by
      gcongr
    rw [z10, z8]
    have hP : 0 ≤ ‖jden (pairLift v) τ‖ ^ (-(8 : ℝ)) := by positivity
    calc ‖jden (pairLift v) τ‖⁻¹ ^ 2 * ‖jden (pairLift v) τ‖ ^ (-(8 : ℝ)) +
          2 / (π * τ.im) * ‖jden (pairLift v) τ‖ ^ (-(8 : ℝ))
        = (‖jden (pairLift v) τ‖⁻¹ ^ 2 + 2 / (π * τ.im)) *
          ‖jden (pairLift v) τ‖ ^ (-(8 : ℝ)) := by ring
      _ ≤ (τ.im⁻¹ ^ 2 + 2 / (π * τ.im)) * (rOne ^ (-(8 : ℝ)) * ‖x‖ ^ (-(8 : ℝ))) := by
          gcongr
          exact b8
      _ ≤ betaDecayG τ.im * ‖x‖ ^ (-(8 : ℝ)) := by
          unfold betaDecayG
          have : 0 ≤ Real.exp (-(π * τ.im)) * (1 + 2 / (π * τ.im)) *
              ‖x‖ ^ (-(8 : ℝ)) := by positivity
          nlinarith


/-- **The decay bound on `P^J`**: for `|Re τ| ≤ 1`, `Im τ ≥ 1`,
`|P^J(τ, z)| ≤ e^{2πy²/v} β(v) S₈`, and `β(v) → 0`. -/
theorem norm_pjSeries_le_decayG {τ : ℂ} (hu : |τ.re| ≤ 1) (hv : 1 ≤ τ.im) (z : ℂ) :
    ‖(pjSeriesG sd) τ z‖ ≤ Real.exp (2 * π * z.im ^ 2 / τ.im) * (betaDecayG τ.im * sEight) := by
  have hτ : 0 < τ.im := by linarith
  have hb := fun v ↦ (norm_pjTerm_le_decayG sd) v hu hv z
  have hs : Summable fun v : Pairs ↦ Real.exp (2 * π * z.im ^ 2 / τ.im) *
      (betaDecayG τ.im * ‖(v : Fin 2 → ℤ)‖ ^ (-(8 : ℝ))) :=
    (summable_sEight.mul_left _).mul_left _
  have hn : Summable fun v : Pairs ↦ ‖(pjTermG sd) v τ z‖ :=
    hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb
  calc ‖(pjSeriesG sd) τ z‖ ≤ ∑' v, ‖(pjTermG sd) v τ z‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' v : Pairs, Real.exp (2 * π * z.im ^ 2 / τ.im) *
        (betaDecayG τ.im * ‖(v : Fin 2 → ℤ)‖ ^ (-(8 : ℝ))) := hn.tsum_le_tsum hb hs
    _ = _ := by rw [tsum_mul_left, tsum_mul_left, sEight]


end Decay

section PJExpansion

open TauTrack.Siegel TauTrack.Siegel.PlusSpace

variable (sd : JSeed)

theorem pjFun_add_oneG (τ z : ℂ) : (pjFunG sd) (τ + 1) z = (pjFunG sd) τ z := by
  by_cases hτ : 0 < τ.im
  · have hτ' : 0 < (τ + 1).im := by simpa using hτ
    rw [(pjFun_of_posG sd) hτ', (pjFun_of_posG sd) hτ, (pjSeries_add_oneG sd) hτ]
  · simp [pjFunG, hτ]

theorem pjFun_add_one_rightG (τ z : ℂ) : (pjFunG sd) τ (z + 1) = (pjFunG sd) τ z := by
  by_cases hτ : 0 < τ.im
  · rw [(pjFun_of_posG sd) hτ, (pjFun_of_posG sd) hτ, (pjSeries_add_one_rightG sd) hτ]
  · simp [pjFunG, hτ]

theorem pjFun_diffG : ∀ p ∈ jDom, DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ (pjFunG sd) q.1 q.2) p :=
  fun p hp ↦ (pjFun_holoG sd) p hp

/-- **The Fourier expansion of `P^J`**: `P^J(τ, z) = Σ_{n, r} c(n, r) e(nτ + rz)`. -/
theorem hasSum_coefJ_pjFunG {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ coefJ (pjFunG sd) nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      ((pjFunG sd) τ z) :=
  hasSum_coefJ (pjFun_add_oneG sd) (pjFun_add_one_rightG sd) (pjFun_diffG sd) hτ z

/-- The decay bound on every horizontal line `Im τ = v ≥ 1`, after reducing `Re τ` mod `1`. -/
theorem norm_pjFun_le_decayG {v : ℝ} (hv : 1 ≤ v) (u x y : ℝ) :
    ‖pjFunG sd (u + v * I) (x + y * I)‖ ≤
      Real.exp (2 * π * y ^ 2 / v) * (betaDecayG v * sEight) := by
  set k : ℤ := round u
  have hper : Function.Periodic (fun τ ↦ pjFunG sd τ (x + y * I)) 1 :=
    fun τ ↦ pjFun_add_oneG sd τ _
  have e : (pjFunG sd) (u + v * I) (x + y * I) = (pjFunG sd) ((u - k : ℝ) + v * I) (x + y * I) := by
    have h := hper.sub_int_mul_eq (x := ((u : ℂ) + v * I)) k
    rw [← h]
    congr 1
    push_cast
    ring
  have hτ : 0 < (((u - k : ℝ) : ℂ) + v * I).im := by simp; linarith
  rw [e, (pjFun_of_posG sd) hτ]
  have hu : |(((u - k : ℝ) : ℂ) + v * I).re| ≤ 1 := by
    have h := abs_sub_round u
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
    linarith
  have hv' : 1 ≤ (((u - k : ℝ) : ℂ) + v * I).im := by simpa using hv
  have h := (norm_pjSeries_le_decayG sd) hu hv' (x + y * I)
  simpa using h

/-- **The cusp condition**: `c(n, r) = 0` whenever `4n − r² ≤ 0`. The coefficient bound at
height `v`, at `Im z = −rv/2`, gives `|c(n, r)| ≤ e^{(πv/2)(4n − r²)} β(v) S₈ ≤ β(v) S₈ → 0`. -/
theorem coefJ_pjFun_eq_zeroG {n r : ℤ} (h : 4 * n - r ^ 2 ≤ 0) : coefJ (pjFunG sd) n r = 0 := by
  have hcont : ∀ p : ℂ × ℂ, 0 < p.1.im → ContinuousAt (fun p : ℂ × ℂ ↦ (pjFunG sd) p.1 p.2) p :=
    fun p hp ↦ ((pjFun_holoG sd) p hp).continuousAt
  have hS8 : 0 ≤ sEight := tsum_nonneg fun _ ↦ by positivity
  have key : ∀ v : ℝ, 1 ≤ v → ‖coefJ (pjFunG sd) n r‖ ≤ betaDecayG v * sEight := by
    intro v hv
    have hv0 : 0 < v := by linarith
    set y : ℝ := -(r * v / 2) with hy
    have hb := norm_coef_mul_exp_le (fun τ hτ z ↦ (hasSum_coefJ_pjFunG sd) hτ z) hcont hv0 y
      (fun u x ↦ (norm_pjFun_le_decayG sd) hv u x y) n r
    have hS : 0 ≤ betaDecayG v * sEight := mul_nonneg (betaDecay_nonnegG hv0) hS8
    have hexp : Real.exp (2 * π * y ^ 2 / v) * Real.exp (2 * π * (n * v + r * y)) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]
      have e : 2 * π * y ^ 2 / v + 2 * π * (n * v + r * y) =
          π * v / 2 * ((4 * n - r ^ 2 : ℤ) : ℝ) := by
        rw [hy]
        push_cast
        field_simp
        ring
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by exact_mod_cast h)
    calc ‖coefJ (pjFunG sd) n r‖
        = ‖coefJ (pjFunG sd) n r‖ * Real.exp (-(2 * π * (n * v + r * y))) *
            Real.exp (2 * π * (n * v + r * y)) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ Real.exp (2 * π * y ^ 2 / v) * (betaDecayG v * sEight) *
            Real.exp (2 * π * (n * v + r * y)) := by gcongr
      _ = (Real.exp (2 * π * y ^ 2 / v) * Real.exp (2 * π * (n * v + r * y))) *
            (betaDecayG v * sEight) := by ring
      _ ≤ 1 * (betaDecayG v * sEight) := by gcongr
      _ = betaDecayG v * sEight := one_mul _
  have ht : Tendsto (fun v ↦ betaDecayG v * sEight) atTop (𝓝 0) := by
    simpa using tendsto_betaDecayG.mul_const sEight
  have h0 : ‖coefJ (pjFunG sd) n r‖ ≤ 0 := ge_of_tendsto ht (eventually_atTop.mpr ⟨1, key⟩)
  exact norm_le_zero_iff.mp h0

/-- **The Jacobi Poincaré series of a seed is in `J^cusp_{10,1}`.** -/
noncomputable def pjJacobiG : JacobiForm 10 1 where
  toFun := (pjFunG sd)
  holo := (pjFun_holoG sd)
  modular := fun p q r s h _ hτ z ↦ (pjFun_modularG sd) p q r s h hτ z
  elliptic := (pjFun_ellipticG sd)
  expansion := ⟨coefJ (pjFunG sd), fun n r hc ↦ by
      by_contra h'
      exact hc ((coefJ_pjFun_eq_zeroG sd) (by linarith)),
    fun _ hτ z ↦ (hasSum_coefJ_pjFunG sd) hτ z⟩

theorem pjJacobi_toFunG : (pjJacobiG sd).toFun = (pjFunG sd) := rfl

theorem indexOneC_pj_nonposG : ∀ N ≤ 0, indexOneC (coefJ (pjFunG sd)) N = 0 := by
  intro N hN
  unfold indexOneC
  split_ifs with h0 h3
  · exact (coefJ_pjFun_eq_zeroG sd) (by rw [zero_pow two_ne_zero]; omega)
  · exact (coefJ_pjFun_eq_zeroG sd) (by rw [one_pow]; omega)
  · rfl

theorem hasSum_jc_pjG {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ jc (indexOneC (coefJ (pjFunG sd))) nr.1 nr.2 *
      cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) ((pjJacobiG sd).toFun τ z) := by
  have h := (hasSum_coefJ_pjFunG sd) hτ z
  rw [(pjJacobi_toFunG sd)]
  convert h using 1
  funext nr
  rw [jc_indexOneC (pjJacobiG sd) (fun τ hτ z ↦ (hasSum_coefJ_pjFunG sd) hτ z)]

/-- **The plus form `P ∈ S⁺_{19/2}` of `P^J`.** -/
noncomputable def pjPlusG : PlusCuspForm (((9 : ℕ) : ℤ) + 1) :=
  toPlusCuspForm (m := 5) nine_hkm (by norm_num) (indexOneC_pj_nonposG sd) (pjJacobiG sd)
    fun _ hτ z ↦ (hasSum_jc_pjG sd) hτ z

theorem pjPlus_coeffG : (pjPlusG sd).coeff = discPart (indexOneC (coefJ (pjFunG sd))) := rfl


end PJExpansion

section PoincareFibre

open TauTrack.RankinSelberg (Pairs pairLift)
open TauTrack.Siegel (JLaw)

variable (sd : JSeed)

theorem continuous_seedG {τ : ℂ} (hτ : 0 < τ.im) : Continuous (sd.f τ) :=
  continuous_iff_continuousAt.mpr fun z ↦
    (sd.diff (τ, z) hτ).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)

theorem continuous_pjTermG (v : Pairs) {τ : ℂ} (hτ : 0 < τ.im) : Continuous ((pjTermG sd) v τ) :=
  continuous_iff_continuousAt.mpr fun z ↦ ((differentiableAt_pjTerm_sndG sd) v hτ z).continuousAt

variable {Ψ : ℂ → ℂ → ℂ} (hΨ : ∀ g : SL(2, ℤ), JLaw 10 1 Ψ g)
  (hΨe : ∀ (l n : ℤ) (τ z : ℂ),
    Ψ τ (z + l * τ + n) = cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * Ψ τ z)
  (hΨc : ∀ τ : ℂ, 0 < τ.im → Continuous (Ψ τ))

include hΨ hΨe hΨc in
/-- **One term of `P^J` on the fibre**: `∫_{ℂ/Λ_τ} ρ(f|γ, Ψ) = ∫_{ℂ/Λ_{γτ}} ρ(f, Ψ)`. -/
theorem fib_pjTermG (v : Pairs) {τ : ℂ} (hτ : 0 < τ.im) :
    fib (jdens ((pjTermG sd) v) Ψ τ) τ =
      fib (jdens sd.f Ψ (jmob (pairLift v) τ)) (jmob (pairLift v) τ) := by
  have hτ' := im_jmob_pos (pairLift v) hτ
  have e : jdens (pjTermG sd v) Ψ τ =
      jdens (jslash (pairLift v) sd.f) (jslash (pairLift v) Ψ) τ := by
    funext z
    unfold jdens
    rw [jslash_eq_self (hΨ _) hτ z]
    rfl
  rw [e]
  exact fib_jdens_jslash _ hτ (continuous_jdens ((continuous_seedG sd) hτ') (hΨc _ hτ'))
    (latPer_jdens hτ' (fun l n z ↦ sd.elliptic l n _ z) (fun l n z ↦ hΨe l n _ z))

include hΨ hΨe hΨc in
/-- **The unfolding on the fibre**: `∫_{ℂ/Λ_τ} ρ(P^J, Ψ) = Σ_{(c,d)} ∫_{ℂ/Λ_{γτ}} ρ(f, Ψ)`. -/
theorem hasSum_fib_pjFunG {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun v : Pairs ↦ fib (jdens sd.f Ψ (jmob (pairLift v) τ)) (jmob (pairLift v) τ))
      (fib (jdens (pjFunG sd) Ψ τ) τ) := by
  have e : (fun v : Pairs ↦ fib (jdens sd.f Ψ (jmob (pairLift v) τ)) (jmob (pairLift v) τ)) =
      fun v ↦ fib (jdens (pjTermG sd v) Ψ τ) τ :=
    funext fun v ↦ (fib_pjTermG sd hΨ hΨe hΨc v hτ).symm
  rw [e]
  set S : Set ℂ := (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + p.2 * τ) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hcS : Continuous fun p : ℝ × ℝ ↦ (p.1 : ℂ) + p.2 * τ :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image hcS
  have hK : IsCompact ((fun w : ℂ ↦ (τ, w)) '' S) :=
    hS.image (continuous_const.prodMk continuous_id)
  have hKU : (fun w : ℂ ↦ (τ, w)) '' S ⊆ jDom := by
    rintro _ ⟨w, _, rfl⟩
    exact hτ
  obtain ⟨u, hu, hub⟩ := (exists_majorantG sd) hK hKU
  set R : ℂ → ℂ := fun w ↦ conj (Ψ τ w) *
    ((τ.im ^ 10 * Real.exp (-(4 * π * w.im ^ 2 / τ.im)) : ℝ) : ℂ) with hRdef
  have hRc : Continuous R := (Complex.continuous_conj.comp (hΨc τ hτ)).mul
    (Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
      (((continuous_const.mul ((Complex.continuous_im).pow 2)).div_const _).neg))))
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hRc.continuousOn
  have hd : ∀ (φ : ℂ → ℂ → ℂ) w, jdens φ Ψ τ w = φ τ w * R w := fun φ w ↦ by
    simp only [jdens, hRdef]
    ring
  refine hasSum_fib_of_bound (u := fun v ↦ u v * M)
    (fun v ↦ continuous_jdens ((continuous_pjTermG sd) v hτ) (hΨc τ hτ)) (hu.mul_right M) ?_ ?_
  · intro v a b ha hb
    have hw : (a : ℂ) + b * τ ∈ S := ⟨(a, b), ⟨ha, hb⟩, rfl⟩
    have h1 := hub v (τ, (a : ℂ) + b * τ) ⟨_, hw, rfl⟩
    have h2 := hM _ hw
    rw [hd, norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  · intro a b
    have h := ((summable_pjTermG sd) hτ ((a : ℂ) + b * τ)).hasSum.mul_right (R ((a : ℂ) + b * τ))
    have e2 : jdens (pjFunG sd) Ψ τ ((a : ℂ) + b * τ) =
        (∑' v : Pairs, (pjTermG sd) v τ ((a : ℂ) + b * τ)) * R ((a : ℂ) + b * τ) := by
      rw [hd, (pjFun_of_posG sd) hτ]
      rfl
    rw [e2]
    convert h using 1
    funext v
    exact hd _ _


end PoincareFibre

end TauTrack.ShimuraKohnen
