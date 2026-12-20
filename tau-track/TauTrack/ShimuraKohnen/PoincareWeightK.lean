module

public import TauTrack.ShimuraKohnen.PoincarePairingN
public import TauTrack.ShimuraKohnen.AdjointD
public import TauTrack.ShimuraKohnen.LiftWitnessTwelve

/-!
# Weight-`2m` Jacobi Poincaré series, plus-space pairing, and adjoint `PlusPairK`

Generalizes `PoincareSeed`, `PoincareSeedN`, `PoincareTheta`, `PoincarePairing`,
`PoincarePairingN`, and `AdjointD.adjPair` uniformly to every even Jacobi weight `k = 2m`
(`m ≥ 5`, half-integral weight `2m − ½`, `λ = 2m − 1`), reusing the weight-independent machinery
of the existing Poincaré files via `jslashK k = j^{10 − k} · jslash` and
`jdensK k = v^{k − 10} · jdens`.

* **Weight-`k` slash and Poincaré series.** `jslashK`, `pjTermGK`, `pjSeriesGK`, `pjFunGK`,
  `pjJacobiGK : JacobiForm (2 * m) 1`, `pjPlusGK`, and **`pjPlusK m hm n r hN`** in
  `PlusCuspForm ((2 * m : ℕ) : ℤ)` for every `m ≥ 5` and `4n − r² ≥ 3`.
* **Weight-`2m` fibre unfolding and theta components.** `jdensK`, `wvK`, `fib_jdensK_psiY`,
  `hasSum_fib_pjFunGK`, `hasSum_pjGK_components`, and `hasSum_pjNK_components`.
* **Weight-`2m` plus pairs and generic adjoint.** `PlusLawsK m`, `nYK m`, **`PlusPairK m`**,
  `PlusPairK.ofPlus`, `KDatum.adjCK`, and **`KDatum.adjPairK m hm f : PlusPairK m`** for any
  `m ≥ 3` and level-one cusp form `f : CuspForm 𝒮ℒ ((2 * (2 * m - 1) : ℕ) : ℤ)`.
* **Unfolded pairing and coefficient reproduction.** **`kappaNK m N`**
  (`Γ(2m − 3/2) / (πN)^{2m − 3/2}`), `uFNK`, `uWNK`, **`integral_fdo_uWNK`**,
  `integral_fdo_pjPlusK_pair`, `integral_compY_fourierK`, `plusInnerK`, `plusInnerK_pjPlusK`,
  **`plusPetK`**, `plusPetK_pos`, **`pjPlusK_eq_smul_of_finrank_eq_one`**, and
  **`pjPlusK_twelve_eq_smul`** (for `m = 6`, `hTwelve` / `φ_{12,1}`).

No named inputs.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate Interval MatrixGroups UpperHalfPlane ModularForm

namespace TauTrack.ShimuraKohnen

open TauTrack.RankinSelberg (Pairs pairLift pairLift_row isCoprime_pair strip GammaInf
  cosetOfPair measurableSet_strip pt im_pt coe_pt)
open TauTrack.Siegel TauTrack.Siegel.PlusSpace

/-! ## Weight-`k` Jacobi slash and Poincaré series from any `JSeed` -/

section SlashAndSeriesK

/-- The weight-`k`, index-`1` Jacobi slash:
`(f|_{k,1} g)(τ, z) = j^{−k} e(−c z² / j) f(gτ, z/j)`. -/
noncomputable def jslashK (k : ℤ) (g : SL(2, ℤ)) (f : ℂ → ℂ → ℂ) (τ z : ℂ) : ℂ :=
  jden g τ ^ (-k) * cexp (-(2 * π * I * ((g 1 0 : ℂ) * z ^ 2 / jden g τ))) *
    f (jmob g τ) (z / jden g τ)

theorem jslashK_eq_mul_jslash (k : ℤ) (g : SL(2, ℤ)) (f : ℂ → ℂ → ℂ) {τ : ℂ} (hτ : 0 < τ.im)
    (z : ℂ) : jslashK k g f τ z = jden g τ ^ (10 - k) * jslash g f τ z := by
  have hj := jden_ne_zero g hτ
  unfold jslashK jslash
  rw [← mul_assoc, ← mul_assoc, ← zpow_add₀ hj]
  congr 3
  ring

theorem jslashK_mul (k : ℤ) (g h : SL(2, ℤ)) (f : ℂ → ℂ → ℂ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jslashK k h (jslashK k g f) τ z = jslashK k (g * h) f τ z := by
  have ez : z / jden (g * h) τ = z / jden h τ / jden g (jmob h τ) := by
    rw [jden_mul g h hτ, div_div, mul_comm]
  simp only [jslashK]
  rw [index_cocycle g h hτ z, ez, jden_mul g h hτ, jmob_mul g h hτ, mul_zpow, mul_add, neg_add,
    Complex.exp_add]
  ring

theorem jslashK_congr (k : ℤ) (g : SL(2, ℤ)) {f f' : ℂ → ℂ → ℂ}
    (hff : ∀ τ : ℂ, 0 < τ.im → ∀ z, f τ z = f' τ z) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jslashK k g f τ z = jslashK k g f' τ z := by
  simp only [jslashK, hff _ (im_jmob_pos g hτ)]

theorem jslashK_of_row (k : ℤ) {g : SL(2, ℤ)} (h0 : g 1 0 = 0) (h1 : g 1 1 = 1)
    {f : ℂ → ℂ → ℂ} (hf : ∀ τ z : ℂ, ∀ n : ℤ, f (τ + n) z = f τ z) (τ z : ℂ) :
    jslashK k g f τ z = f τ z := by
  have hdet := det_SL2 g
  rw [h0, h1] at hdet
  have ha : g 0 0 = 1 := by linarith
  have hj : jden g τ = 1 := by simp [jden, h0, h1]
  have hm : jmob g τ = τ + (g 0 1 : ℤ) := by simp [jmob, hj, ha]
  rw [jslashK, hj, hm, hf, h0]
  simp

theorem jslashK_eq_of_row (k : ℤ) {g g' : SL(2, ℤ)}
    (hrow : (g : Matrix (Fin 2) (Fin 2) ℤ) 1 = (g' : Matrix (Fin 2) (Fin 2) ℤ) 1)
    {f : ℂ → ℂ → ℂ} (hf : ∀ τ z : ℂ, ∀ n : ℤ, f (τ + n) z = f τ z) {τ : ℂ} (hτ : 0 < τ.im)
    (z : ℂ) : jslashK k g f τ z = jslashK k g' f τ z := by
  have h10 : g 1 0 = g' 1 0 := congrFun hrow 0
  have h11 : g 1 1 = g' 1 1 := congrFun hrow 1
  have hu : g = (g * g'⁻¹) * g' := by group
  have hdet := det_SL2 g'
  have hu0 : (g * g'⁻¹) 1 0 = 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp [h10, h11]
    ring
  have hu1 : (g * g'⁻¹) 1 1 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp [h10, h11]
    linarith
  rw [hu, ← jslashK_mul k _ _ _ hτ]
  exact jslashK_congr k g' (fun τ _ z ↦ jslashK_of_row k hu0 hu1 hf τ z) hτ z

theorem jslashK_elliptic (k : ℤ) (g : SL(2, ℤ)) {f : ℂ → ℂ → ℂ}
    (hf : ∀ (l n : ℤ) (τ z : ℂ),
      f τ (z + l * τ + n) = cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * f τ z)
    (l n : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jslashK k g f τ (z + l * τ + n) =
      cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * jslashK k g f τ z := by
  rw [jslashK_eq_mul_jslash k g f hτ, jslashK_eq_mul_jslash k g f hτ, jslash_elliptic g hf l n hτ z]
  ring

theorem jslashK_tsum {ι : Type*} (k : ℤ) (h : SL(2, ℤ)) (F : ι → ℂ → ℂ → ℂ) (τ z : ℂ) :
    jslashK k h (fun τ' z' ↦ ∑' i, F i τ' z') τ z = ∑' i, jslashK k h (F i) τ z := by
  unfold jslashK
  rw [← tsum_mul_left]

theorem jslashK_eq_self {k : ℤ} {Ψ : ℂ → ℂ → ℂ} {g : SL(2, ℤ)} (hΨ : JLaw k 1 Ψ g)
    {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) : jslashK k g Ψ τ z = Ψ τ z := by
  have hj := jden_ne_zero g hτ
  rw [jslashK, hΨ τ hτ z]
  have e1 : cexp (-(2 * π * I * ((g 1 0 : ℂ) * z ^ 2 / jden g τ))) *
      cexp (2 * π * I * ((1 : ℤ) : ℂ) * ((g 1 0 : ℂ) * z ^ 2 / jden g τ)) = 1 := by
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast
    ring
  have e2 : jden g τ ^ (-k) * jden g τ ^ k = 1 := by
    rw [← zpow_add₀ hj]
    simp
  calc _ = (jden g τ ^ (-k) * jden g τ ^ k) *
        (cexp (-(2 * π * I * ((g 1 0 : ℂ) * z ^ 2 / jden g τ))) *
          cexp (2 * π * I * ((1 : ℤ) : ℂ) * ((g 1 0 : ℂ) * z ^ 2 / jden g τ))) * Ψ τ z := by
        ring
    _ = Ψ τ z := by rw [e1, e2, one_mul, one_mul]

/-- The term `f|_{k,1} γ_v` at the coprime pair `v`. -/
noncomputable def pjTermGK (k : ℤ) (sd : JSeed) (v : Pairs) (τ z : ℂ) : ℂ :=
  jslashK k (pairLift v) sd.f τ z

/-- The weight-`k`, index-`1` Jacobi Poincaré series of a seed `sd`. -/
noncomputable def pjSeriesGK (k : ℤ) (sd : JSeed) (τ z : ℂ) : ℂ :=
  ∑' v : Pairs, pjTermGK k sd v τ z

theorem jslashK_pjSeriesGK (k : ℤ) (sd : JSeed) (h : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jslashK k h (pjSeriesGK k sd) τ z = pjSeriesGK k sd τ z := by
  have e1 : jslashK k h (pjSeriesGK k sd) τ z = ∑' v, jslashK k h (pjTermGK k sd v) τ z :=
    jslashK_tsum k h (pjTermGK k sd) τ z
  have e2 := (pairsEquiv h).tsum_eq (fun v ↦ pjTermGK k sd v τ z)
  rw [e1, pjSeriesGK, ← e2]
  refine tsum_congr fun v ↦ ?_
  change jslashK k h (jslashK k (pairLift v) sd.f) τ z =
    jslashK k (pairLift (pairsEquiv h v)) sd.f τ z
  rw [jslashK_mul k _ _ _ hτ]
  exact jslashK_eq_of_row k (row_pairLift_mul v h) sd.add_int hτ z

theorem pjSeriesGK_elliptic (k : ℤ) (sd : JSeed) (l n : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    pjSeriesGK k sd τ (z + l * τ + n) =
      cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * pjSeriesGK k sd τ z := by
  rw [pjSeriesGK, pjSeriesGK, ← tsum_mul_left]
  exact tsum_congr fun v ↦ jslashK_elliptic k _ sd.elliptic l n hτ z

theorem norm_jslashK_seed_le (k : ℤ) (sd : JSeed) (g : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im)
    (z : ℂ) :
    ‖jslashK k g sd.f τ z‖ ≤ Real.exp (2 * π * z.im ^ 2 / τ.im) * ‖jden g τ‖ ^ (-k) *
      (Real.exp (-(π * (jmob g τ).im)) * (1 + 2 / (π * (jmob g τ).im))) := by
  have hj := jden_ne_zero g hτ
  have hjn : 0 < ‖jden g τ‖ := norm_pos_iff.mpr hj
  rw [jslashK_eq_mul_jslash k g sd.f hτ z, norm_mul, norm_zpow]
  have h10 := norm_jslash_seed_leG sd g hτ z
  have hpow : ‖jden g τ‖ ^ (10 - k) * ‖jden g τ‖ ^ (-10 : ℤ) = ‖jden g τ‖ ^ (-k) := by
    rw [← zpow_add₀ hjn.ne']
    congr 1; ring
  calc ‖jden g τ‖ ^ (10 - k) * ‖jslash g sd.f τ z‖
      ≤ ‖jden g τ‖ ^ (10 - k) * (Real.exp (2 * π * z.im ^ 2 / τ.im) * ‖jden g τ‖ ^ (-10 : ℤ) *
          (Real.exp (-(π * (jmob g τ).im)) * (1 + 2 / (π * (jmob g τ).im)))) := by gcongr
    _ = Real.exp (2 * π * z.im ^ 2 / τ.im) * (‖jden g τ‖ ^ (10 - k) * ‖jden g τ‖ ^ (-10 : ℤ)) *
          (Real.exp (-(π * (jmob g τ).im)) * (1 + 2 / (π * (jmob g τ).im))) := by ring
    _ = _ := by rw [hpow]

theorem norm_jslashK_seed_le_coarse (k : ℤ) (sd : JSeed) (g : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im)
    (z : ℂ) :
    ‖jslashK k g sd.f τ z‖ ≤ Real.exp (2 * π * z.im ^ 2 / τ.im) *
      (‖jden g τ‖ ^ (-k) + 2 / (π * τ.im) * ‖jden g τ‖ ^ (2 - k)) := by
  have hw := im_jmob_pos g hτ
  have hj := jden_ne_zero g hτ
  have hjn : 0 < ‖jden g τ‖ := norm_pos_iff.mpr hj
  refine (norm_jslashK_seed_le k sd g hτ z).trans ?_
  rw [mul_assoc]
  gcongr
  have h1 : Real.exp (-(π * (jmob g τ).im)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hv' : (jmob g τ).im = τ.im / ‖jden g τ‖ ^ 2 := by
    rw [im_jmob, Complex.normSq_eq_norm_sq]
  have e : ‖jden g τ‖ ^ (-k) * (1 + 2 / (π * (jmob g τ).im)) =
      ‖jden g τ‖ ^ (-k) + 2 / (π * τ.im) * ‖jden g τ‖ ^ (2 - k) := by
    rw [hv', mul_add, mul_one]
    congr 1
    have : ‖jden g τ‖ ^ (2 - k) = ‖jden g τ‖ ^ (-k) * ‖jden g τ‖ ^ 2 := by
      rw [← zpow_natCast, ← zpow_add₀ hjn.ne']
      congr 1; ring
    rw [this]
    field_simp
  calc ‖jden g τ‖ ^ (-k) *
        (Real.exp (-(π * (jmob g τ).im)) * (1 + 2 / (π * (jmob g τ).im)))
      ≤ ‖jden g τ‖ ^ (-k) * (1 * (1 + 2 / (π * (jmob g τ).im))) := by gcongr
    _ = _ := by rw [one_mul, e]

theorem exists_majorantGK {k : ℤ} (hk : 5 ≤ k) (sd : JSeed) {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    (hKU : K ⊆ jDom) :
    ∃ u : Pairs → ℝ, Summable u ∧ ∀ v : Pairs, ∀ p ∈ K, ‖pjTermGK k sd v p.1 p.2‖ ≤ u v := by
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
  have hk2 : (2 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) < k)
  have hk2' : (2 : ℝ) < ((k - 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) < k - 2)
  have hsum1 := (EisensteinSeries.summable_one_div_norm_rpow hk2).subtype
    (· ∈ EisensteinSeries.gammaSet 1 1 0)
  have hsum2 := (EisensteinSeries.summable_one_div_norm_rpow hk2').subtype
    (· ∈ EisensteinSeries.gammaSet 1 1 0)
  refine ⟨fun v ↦ E * (r ^ (-(k : ℝ)) * ‖(v : Fin 2 → ℤ)‖ ^ (-(k : ℝ)) +
    2 / (π * B) * (r ^ (-((k - 2 : ℤ) : ℝ)) * ‖(v : Fin 2 → ℤ)‖ ^ (-((k - 2 : ℤ) : ℝ)))), ?_, ?_⟩
  · exact ((hsum1.mul_left _).add ((hsum2.mul_left _).mul_left _)).mul_left E
  intro v p hp
  have hτ : 0 < p.1.im := hKU hp
  have hBτ : B ≤ p.1.im := isMinOn_iff.mp hmin p hp
  refine (norm_jslashK_seed_le_coarse k sd _ hτ p.2).trans ?_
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
  have b1 := EisensteinSeries.summand_bound_of_mem_verticalStrip (k := (k : ℝ)) (by linarith)
    (v : Fin 2 → ℤ) hB hz
  have b2 := EisensteinSeries.summand_bound_of_mem_verticalStrip (k := ((k - 2 : ℤ) : ℝ))
    (by linarith) (v : Fin 2 → ℤ) hB hz
  have hj : (((v : Fin 2 → ℤ) 0 : ℂ) * (zH : ℂ) + ((v : Fin 2 → ℤ) 1 : ℂ)) =
      jden (pairLift v) p.1 := by rw [jden_pairLift]
  rw [hj] at b1 b2
  have z1 : ‖jden (pairLift v) p.1‖ ^ (-k) = ‖jden (pairLift v) p.1‖ ^ (-(k : ℝ)) := by
    rw [← Real.rpow_intCast]; push_cast; rfl
  have z2 : ‖jden (pairLift v) p.1‖ ^ (2 - k) = ‖jden (pairLift v) p.1‖ ^ (-((k - 2 : ℤ) : ℝ)) := by
    rw [← Real.rpow_intCast]; congr 1; push_cast; ring
  have hBi : 2 / (π * p.1.im) ≤ 2 / (π * B) := by gcongr
  rw [z1, z2]
  change _ ≤ E * (r ^ (-(k : ℝ)) * ‖(v : Fin 2 → ℤ)‖ ^ (-(k : ℝ)) +
    2 / (π * B) * (r ^ (-((k - 2 : ℤ) : ℝ)) * ‖(v : Fin 2 → ℤ)‖ ^ (-((k - 2 : ℤ) : ℝ))))
  gcongr

theorem summable_pjTermGK {k : ℤ} (hk : 5 ≤ k) (sd : JSeed) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun v : Pairs ↦ pjTermGK k sd v τ z := by
  obtain ⟨u, hu, hb⟩ := exists_majorantGK hk sd (isCompact_singleton (x := (τ, z)))
    (by simpa [jDom] using hτ)
  exact Summable.of_norm_bounded hu fun v ↦ hb v (τ, z) rfl

theorem tendstoLocallyUniformlyOn_pjSeriesGK {k : ℤ} (hk : 5 ≤ k) (sd : JSeed) :
    TendstoLocallyUniformlyOn
      (fun t : Finset Pairs ↦ fun p : ℂ × ℂ ↦ ∑ v ∈ t, pjTermGK k sd v p.1 p.2)
      (fun p ↦ pjSeriesGK k sd p.1 p.2) atTop jDom := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_jDom]
  intro K hKU hK
  obtain ⟨u, hu, hb⟩ := exists_majorantGK hk sd hK hKU
  exact tendstoUniformlyOn_tsum hu fun v p hp ↦ hb v p hp

theorem differentiableAt_jslashK_seed (k : ℤ) (sd : JSeed) (g : SL(2, ℤ)) {p : ℂ × ℂ}
    (hp : 0 < p.1.im) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ jslashK k g sd.f q.1 q.2) p := by
  have hj : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ jden g q.1) p :=
    (differentiableAt_fst.const_mul _).add_const _
  have hj0 : jden g p.1 ≠ 0 := jden_ne_zero g hp
  have hjz : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ jden g q.1 ^ (10 - k)) p :=
    hj.zpow (Or.inl hj0)
  refine (hjz.mul (differentiableAt_jslash_seedG sd g hp)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_jDom.mem_nhds hp] with q hq
  exact jslashK_eq_mul_jslash k g sd.f hq q.2

theorem continuousOn_pjSeriesGK {k : ℤ} (hk : 5 ≤ k) (sd : JSeed) :
    ContinuousOn (fun p : ℂ × ℂ ↦ pjSeriesGK k sd p.1 p.2) jDom := by
  refine (tendstoLocallyUniformlyOn_pjSeriesGK hk sd).continuousOn (Frequently.of_forall fun t ↦ ?_)
  refine continuousOn_finsetSum _ fun v _ ↦ fun p hp ↦ ?_
  exact (differentiableAt_jslashK_seed k sd (pairLift v) hp).continuousAt.continuousWithinAt

theorem differentiableAt_pjTermGK_fst (k : ℤ) (sd : JSeed) (v : Pairs) {τ : ℂ} (hτ : 0 < τ.im)
    (z : ℂ) : DifferentiableAt ℂ (fun τ' ↦ pjTermGK k sd v τ' z) τ := by
  have hpair : DifferentiableAt ℂ (fun x : ℂ ↦ (x, z)) τ :=
    differentiableAt_id.prodMk (differentiableAt_const z)
  have h := differentiableAt_jslashK_seed k sd (pairLift v) (p := (τ, z)) hτ
  exact h.comp τ hpair

theorem differentiableAt_pjTermGK_snd (k : ℤ) (sd : JSeed) (v : Pairs) {τ : ℂ} (hτ : 0 < τ.im)
    (z : ℂ) : DifferentiableAt ℂ (fun z' ↦ pjTermGK k sd v τ z') z := by
  have hpair : DifferentiableAt ℂ (fun x : ℂ ↦ (τ, x)) z :=
    (differentiableAt_const τ).prodMk differentiableAt_id
  have h := differentiableAt_jslashK_seed k sd (pairLift v) (p := (τ, z)) hτ
  exact h.comp z hpair

theorem differentiableAt_pjSeriesGK_fst {k : ℤ} (hk : 5 ≤ k) (sd : JSeed) {τ : ℂ} (hτ : 0 < τ.im)
    (z : ℂ) : DifferentiableAt ℂ (fun τ' ↦ pjSeriesGK k sd τ' z) τ := by
  set U : Set ℂ := {τ' | 0 < τ'.im}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_im
  have hmaps : MapsTo (fun τ' : ℂ ↦ (τ', z)) U jDom := fun _ h ↦ h
  have hT := (tendstoLocallyUniformlyOn_pjSeriesGK hk sd).comp (fun τ' : ℂ ↦ (τ', z)) hmaps
    (continuous_id.prodMk continuous_const).continuousOn
  have hd :
      DifferentiableOn ℂ ((fun p : ℂ × ℂ ↦ pjSeriesGK k sd p.1 p.2) ∘ fun τ' : ℂ ↦ (τ', z)) U := by
    refine hT.differentiableOn (Eventually.of_forall fun t ↦ ?_) hU
    intro τ' hτ'
    have : DifferentiableAt ℂ (fun τ'' : ℂ ↦ ∑ v ∈ t, pjTermGK k sd v τ'' z) τ' :=
      DifferentiableAt.fun_sum fun v _ ↦ differentiableAt_pjTermGK_fst k sd v hτ' z
    exact this.differentiableWithinAt
  exact hd.differentiableAt (hU.mem_nhds hτ)

theorem differentiableAt_pjSeriesGK_snd {k : ℤ} (hk : 5 ≤ k) (sd : JSeed) {τ : ℂ} (hτ : 0 < τ.im)
    (z : ℂ) : DifferentiableAt ℂ (fun z' ↦ pjSeriesGK k sd τ z') z := by
  have hmaps : MapsTo (fun z' : ℂ ↦ (τ, z')) univ jDom := fun _ _ ↦ hτ
  have hT := (tendstoLocallyUniformlyOn_pjSeriesGK hk sd).comp (fun z' : ℂ ↦ (τ, z')) hmaps
    (continuous_const.prodMk continuous_id).continuousOn
  have hd : DifferentiableOn ℂ
      ((fun p : ℂ × ℂ ↦ pjSeriesGK k sd p.1 p.2) ∘ fun z' : ℂ ↦ (τ, z')) univ := by
    refine hT.differentiableOn (Eventually.of_forall fun t ↦ ?_) isOpen_univ
    intro z' _
    have : DifferentiableAt ℂ (fun z'' : ℂ ↦ ∑ v ∈ t, pjTermGK k sd v τ z'') z' :=
      DifferentiableAt.fun_sum fun v _ ↦ differentiableAt_pjTermGK_snd k sd v hτ z'
    exact this.differentiableWithinAt
  exact hd.differentiableAt (isOpen_univ.mem_nhds (mem_univ z))

theorem differentiableAt_pjSeriesGK {k : ℤ} (hk : 5 ≤ k) (sd : JSeed) {p : ℂ × ℂ}
    (hp : 0 < p.1.im) : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ pjSeriesGK k sd q.1 q.2) p := by
  set F : (Fin 2 → ℂ) → ℂ := fun w ↦ pjSeriesGK k sd (w 0) (w 1) with hFdef
  set S : Set (Fin 2 → ℂ) := {w | 0 < (w 0).im}
  have hS : IsOpen S := isOpen_lt continuous_const (continuous_im.comp (continuous_apply 0))
  have hcont : Continuous fun w : Fin 2 → ℂ ↦ (w 0, w 1) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  have hc0 : ContinuousOn ((fun p : ℂ × ℂ ↦ pjSeriesGK k sd p.1 p.2) ∘
      fun w : Fin 2 → ℂ ↦ (w 0, w 1)) S :=
    (continuousOn_pjSeriesGK hk sd).comp hcont.continuousOn fun _ hw ↦ hw
  have hc : ContinuousOn F S := hc0
  have hd : ∀ y ∈ S, ∀ i, DifferentiableAt ℂ (fun x ↦ F (Function.update y i x)) (y i) := by
    intro y hy i
    have hy' : 0 < (y 0).im := hy
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · have e : (fun x ↦ F (Function.update y 0 x)) = fun x ↦ pjSeriesGK k sd x (y 1) := by
        funext x
        simp only [hFdef, Function.update_self]
        rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      rw [e]
      exact differentiableAt_pjSeriesGK_fst hk sd hy' (y 1)
    · have e : (fun x ↦ F (Function.update y 1 x)) = fun x ↦ pjSeriesGK k sd (y 0) x := by
        funext x
        simp only [hFdef, Function.update_self]
        rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      rw [e]
      exact differentiableAt_pjSeriesGK_snd hk sd hy' (y 1)
  have han := hc.analyticOnNhd_of_differentiableAt_update hS hd
  set L := (ContinuousLinearEquiv.finTwoArrow ℂ ℂ).symm
  have hLp : L p ∈ S := by show 0 < (L p 0).im; simpa [L] using hp
  have hF : DifferentiableAt ℂ F (L p) := (han _ hLp).differentiableAt
  have hcomp : DifferentiableAt ℂ (F ∘ L) p := hF.comp p L.differentiableAt
  have e : F ∘ L = fun q : ℂ × ℂ ↦ pjSeriesGK k sd q.1 q.2 := by funext q; simp [hFdef, L]
  rwa [e] at hcomp

/-- `P^J` of weight `k` on `ℍ × ℂ`, extended by `0` off `ℍ`. -/
noncomputable def pjFunGK (k : ℤ) (sd : JSeed) (τ z : ℂ) : ℂ :=
  if 0 < τ.im then pjSeriesGK k sd τ z else 0

theorem pjFunGK_of_pos (k : ℤ) (sd : JSeed) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    pjFunGK k sd τ z = pjSeriesGK k sd τ z := by
  simp [pjFunGK, hτ]

theorem jLaw_pjSeriesGK (k : ℤ) (sd : JSeed) (g : SL(2, ℤ)) : JLaw k 1 (pjSeriesGK k sd) g := by
  intro τ hτ z
  have h := jslashK_pjSeriesGK k sd g hτ z
  have hj := jden_ne_zero g hτ
  rw [jslashK] at h
  rw [← h]
  have e1 : jden g τ ^ k * jden g τ ^ (-k) = 1 := by rw [← zpow_add₀ hj]; simp
  have e2 : cexp (2 * π * I * ((1 : ℤ) : ℂ) * ((g 1 0 : ℂ) * z ^ 2 / jden g τ)) *
      cexp (-(2 * π * I * ((g 1 0 : ℂ) * z ^ 2 / jden g τ))) = 1 := by
    rw [← Complex.exp_add]; simp
  calc pjSeriesGK k sd (jmob g τ) (z / jden g τ)
      = (jden g τ ^ k * jden g τ ^ (-k)) *
        (cexp (2 * π * I * ((1 : ℤ) : ℂ) * ((g 1 0 : ℂ) * z ^ 2 / jden g τ)) *
          cexp (-(2 * π * I * ((g 1 0 : ℂ) * z ^ 2 / jden g τ)))) *
        pjSeriesGK k sd (jmob g τ) (z / jden g τ) := by rw [e1, e2]; ring
    _ = _ := by ring

theorem pjFunGK_modular (k : ℤ) (sd : JSeed) (p q r s : ℤ) (h : p * s - q * r = 1)
    {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    pjFunGK k sd ((p * τ + q) / (r * τ + s)) (z / (r * τ + s)) =
      ((r : ℂ) * τ + s) ^ k * cexp (2 * π * I * ((1 : ℤ) : ℂ) * (r * z ^ 2 / (r * τ + s))) *
        pjFunGK k sd τ z := by
  let g : SL(2, ℤ) := ⟨!![p, q; r, s], by rw [Matrix.det_fin_two_of]; exact h⟩
  have hm : jmob g τ = (p * τ + q) / (r * τ + s) := by simp [jmob, jden, g]
  have hd : jden g τ = r * τ + s := by simp [jden, g]
  have hpos : 0 < ((p * τ + q) / (r * τ + s)).im := hm ▸ im_jmob_pos g hτ
  have hL := jLaw_pjSeriesGK k sd g τ hτ z
  rw [hm, hd] at hL
  rw [pjFunGK_of_pos k sd hpos, pjFunGK_of_pos k sd hτ, hL]
  simp [g]

theorem pjFunGK_elliptic (k : ℤ) (sd : JSeed) (l n : ℤ) (τ z : ℂ) :
    pjFunGK k sd τ (z + l * τ + n) =
      cexp (-(2 * π * I * ((1 : ℤ) : ℂ) * (l ^ 2 * τ + 2 * l * z))) * pjFunGK k sd τ z := by
  by_cases hτ : 0 < τ.im
  · rw [pjFunGK_of_pos k sd hτ, pjFunGK_of_pos k sd hτ, pjSeriesGK_elliptic k sd l n hτ z]
    simp
  · simp [pjFunGK, hτ]

theorem pjFunGK_holo {k : ℤ} (hk : 5 ≤ k) (sd : JSeed) (p : ℂ × ℂ) (hp : 0 < p.1.im) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ pjFunGK k sd q.1 q.2) p := by
  refine (differentiableAt_pjSeriesGK hk sd hp).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_jDom.mem_nhds hp] with q hq
  exact pjFunGK_of_pos k sd hq q.2

theorem pjFunGK_add_one (k : ℤ) (sd : JSeed) (τ z : ℂ) :
    pjFunGK k sd (τ + 1) z = pjFunGK k sd τ z := by
  by_cases hτ : 0 < τ.im
  · have hτ' : 0 < (τ + 1).im := by simpa using hτ
    have h := jLaw_pjSeriesGK k sd ModularGroup.T τ hτ z
    have e1 : jmob ModularGroup.T τ = τ + 1 := by simp [jmob, jden, ModularGroup.coe_T]
    have e2 : jden ModularGroup.T τ = 1 := by simp [jden, ModularGroup.coe_T]
    rw [e1, e2, div_one] at h
    rw [pjFunGK_of_pos k sd hτ', pjFunGK_of_pos k sd hτ, h]
    simp [ModularGroup.coe_T]
  · simp [pjFunGK, hτ]

theorem pjFunGK_add_one_right (k : ℤ) (sd : JSeed) (τ z : ℂ) :
    pjFunGK k sd τ (z + 1) = pjFunGK k sd τ z := by
  have h := pjFunGK_elliptic k sd 0 1 τ z
  simpa using h

/-- For `k ≥ 10`, each term at `|Re τ| ≤ 1, Im τ ≥ 1` obeys the same decay bound as weight `10`
(since `|cτ + d| ≥ Im τ ≥ 1` for `c ≠ 0`). -/
theorem norm_pjTermGK_le_decay {k : ℤ} (hk : 10 ≤ k) (sd : JSeed) (v : Pairs) {τ : ℂ}
    (hu : |τ.re| ≤ 1) (hv : 1 ≤ τ.im) (z : ℂ) :
    ‖pjTermGK k sd v τ z‖ ≤ Real.exp (2 * π * z.im ^ 2 / τ.im) *
      (betaDecayG τ.im * ‖(v : Fin 2 → ℤ)‖ ^ (-(8 : ℝ))) := by
  have hτ : 0 < τ.im := by linarith
  set x : Fin 2 → ℤ := (v : Fin 2 → ℤ)
  have hjv := jden_pairLift v τ
  have hj1 : 1 ≤ ‖jden (pairLift v) τ‖ := by
    by_cases hc : x 0 = 0
    · have hd : x 1 = 1 ∨ x 1 = -1 := by
        have : IsCoprime (0 : ℤ) (x 1) := by rw [← hc]; exact isCoprime_pair v
        exact Int.isUnit_iff.mp (isCoprime_zero_left.mp this)
      rw [hjv]
      change 1 ≤ ‖((x 0 : ℤ) : ℂ) * τ + ((x 1 : ℤ) : ℂ)‖
      rcases hd with h | h <;> simp [hc, h]
    · have him : (jden (pairLift v) τ).im = (x 0 : ℝ) * τ.im := by rw [hjv]; simp [x]
      have hc1 : (1 : ℝ) ≤ |(x 0 : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hc
      calc (1 : ℝ) ≤ τ.im := hv
        _ ≤ |(x 0 : ℝ)| * τ.im := le_mul_of_one_le_left hτ.le hc1
        _ = |(jden (pairLift v) τ).im| := by rw [him, abs_mul, abs_of_pos hτ]
        _ ≤ ‖jden (pairLift v) τ‖ := Complex.abs_im_le_norm _
  have hle1 : ‖jden (pairLift v) τ‖ ^ (10 - k) ≤ 1 := by
    have hpow : 1 ≤ ‖jden (pairLift v) τ‖ ^ (k - 10) := one_le_zpow₀ hj1 (by omega)
    rw [show 10 - k = -(k - 10) by ring, zpow_neg]
    exact inv_le_one_of_one_le₀ hpow
  calc ‖pjTermGK k sd v τ z‖
      = ‖jden (pairLift v) τ‖ ^ (10 - k) * ‖pjTermG sd v τ z‖ := by
        unfold pjTermGK pjTermG
        rw [jslashK_eq_mul_jslash k _ _ hτ z, norm_mul, norm_zpow]
    _ ≤ 1 * ‖pjTermG sd v τ z‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
    _ = ‖pjTermG sd v τ z‖ := one_mul _
    _ ≤ _ := norm_pjTerm_le_decayG sd v hu hv z

theorem norm_pjSeriesGK_le_decay {k : ℤ} (hk : 10 ≤ k) (sd : JSeed) {τ : ℂ} (hu : |τ.re| ≤ 1)
    (hv : 1 ≤ τ.im) (z : ℂ) :
    ‖pjSeriesGK k sd τ z‖ ≤ Real.exp (2 * π * z.im ^ 2 / τ.im) * (betaDecayG τ.im * sEight) := by
  have hb := fun v ↦ norm_pjTermGK_le_decay hk sd v hu hv z
  have hs : Summable fun v : Pairs ↦ Real.exp (2 * π * z.im ^ 2 / τ.im) *
      (betaDecayG τ.im * ‖(v : Fin 2 → ℤ)‖ ^ (-(8 : ℝ))) :=
    (summable_sEight.mul_left _).mul_left _
  have hn : Summable fun v : Pairs ↦ ‖pjTermGK k sd v τ z‖ :=
    hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb
  calc ‖pjSeriesGK k sd τ z‖ ≤ ∑' v, ‖pjTermGK k sd v τ z‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' v : Pairs, Real.exp (2 * π * z.im ^ 2 / τ.im) *
        (betaDecayG τ.im * ‖(v : Fin 2 → ℤ)‖ ^ (-(8 : ℝ))) := hn.tsum_le_tsum hb hs
    _ = _ := by rw [tsum_mul_left, tsum_mul_left, sEight]

theorem hasSum_coefJ_pjFunGK {k : ℤ} (hk : 5 ≤ k) (sd : JSeed) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦
        coefJ (pjFunGK k sd) nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (pjFunGK k sd τ z) :=
  hasSum_coefJ (pjFunGK_add_one k sd) (pjFunGK_add_one_right k sd)
    (fun p hp ↦ pjFunGK_holo hk sd p hp) hτ z

theorem norm_pjFunGK_le_decay {k : ℤ} (hk : 10 ≤ k) (sd : JSeed) {v : ℝ} (hv : 1 ≤ v)
    (u x y : ℝ) :
    ‖pjFunGK k sd (u + v * I) (x + y * I)‖ ≤
      Real.exp (2 * π * y ^ 2 / v) * (betaDecayG v * sEight) := by
  set j : ℤ := round u
  have hper : Function.Periodic (fun τ ↦ pjFunGK k sd τ (x + y * I)) 1 :=
    fun τ ↦ pjFunGK_add_one k sd τ _
  have e : pjFunGK k sd (u + v * I) (x + y * I) =
      pjFunGK k sd ((u - j : ℝ) + v * I) (x + y * I) := by
    have h := hper.sub_int_mul_eq (x := ((u : ℂ) + v * I)) j
    rw [← h]; congr 1; push_cast; ring
  have hτ : 0 < (((u - j : ℝ) : ℂ) + v * I).im := by simp; linarith
  rw [e, pjFunGK_of_pos k sd hτ]
  have hu : |(((u - j : ℝ) : ℂ) + v * I).re| ≤ 1 := by
    have h := abs_sub_round u
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
    linarith
  have hv' : 1 ≤ (((u - j : ℝ) : ℂ) + v * I).im := by simpa using hv
  simpa using norm_pjSeriesGK_le_decay hk sd hu hv' (x + y * I)

theorem coefJ_pjFunGK_eq_zero {k : ℤ} (hk : 10 ≤ k) (sd : JSeed) {n r : ℤ}
    (h : 4 * n - r ^ 2 ≤ 0) : coefJ (pjFunGK k sd) n r = 0 := by
  have hcont : ∀ p : ℂ × ℂ, 0 < p.1.im → ContinuousAt (fun p : ℂ × ℂ ↦ pjFunGK k sd p.1 p.2) p :=
    fun p hp ↦ (pjFunGK_holo (by omega) sd p hp).continuousAt
  have hS8 : 0 ≤ sEight := tsum_nonneg fun _ ↦ by positivity
  have key : ∀ v : ℝ, 1 ≤ v → ‖coefJ (pjFunGK k sd) n r‖ ≤ betaDecayG v * sEight := by
    intro v hv
    have hv0 : 0 < v := by linarith
    set y : ℝ := -(r * v / 2) with hy
    have hb := norm_coef_mul_exp_le (fun τ hτ z ↦ hasSum_coefJ_pjFunGK (by omega) sd hτ z) hcont
      hv0 y (fun u x ↦ norm_pjFunGK_le_decay hk sd hv u x y) n r
    have hS : 0 ≤ betaDecayG v * sEight := mul_nonneg (betaDecay_nonnegG hv0) hS8
    have hexp : Real.exp (2 * π * y ^ 2 / v) * Real.exp (2 * π * (n * v + r * y)) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]
      have e : 2 * π * y ^ 2 / v + 2 * π * (n * v + r * y) =
          π * v / 2 * ((4 * n - r ^ 2 : ℤ) : ℝ) := by
        rw [hy]; push_cast; field_simp; ring
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by exact_mod_cast h)
    calc ‖coefJ (pjFunGK k sd) n r‖
        = ‖coefJ (pjFunGK k sd) n r‖ * Real.exp (-(2 * π * (n * v + r * y))) *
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
  exact norm_le_zero_iff.mp (ge_of_tendsto ht (eventually_atTop.mpr ⟨1, key⟩))

/-- The weight-`k` (`k ≥ 10`), index-`1` Jacobi Poincaré series of a seed `sd`. -/
noncomputable def pjJacobiGK {k : ℤ} (hk : 10 ≤ k) (sd : JSeed) : JacobiForm k 1 where
  toFun := pjFunGK k sd
  holo := pjFunGK_holo (by omega) sd
  modular := fun p q r s h _ hτ z ↦ pjFunGK_modular k sd p q r s h hτ z
  elliptic := pjFunGK_elliptic k sd
  expansion := ⟨coefJ (pjFunGK k sd), fun n r hc ↦ by
      by_contra h'
      exact hc (coefJ_pjFunGK_eq_zero hk sd (by linarith)),
    fun _ hτ z ↦ hasSum_coefJ_pjFunGK (by omega) sd hτ z⟩

theorem pjJacobiGK_toFun {k : ℤ} (hk : 10 ≤ k) (sd : JSeed) :
    (pjJacobiGK hk sd).toFun = pjFunGK k sd := rfl

theorem indexOneC_pjGK_nonpos {k : ℤ} (hk : 10 ≤ k) (sd : JSeed) :
    ∀ N ≤ 0, indexOneC (coefJ (pjFunGK k sd)) N = 0 := by
  intro N hN
  unfold indexOneC
  split_ifs with h0 h3
  · exact coefJ_pjFunGK_eq_zero hk sd (by rw [zero_pow two_ne_zero]; omega)
  · exact coefJ_pjFunGK_eq_zero hk sd (by rw [one_pow]; omega)
  · rfl

theorem hasSum_jc_pjGK {k : ℤ} (hk : 10 ≤ k) (sd : JSeed) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ jc (indexOneC (coefJ (pjFunGK k sd))) nr.1 nr.2 *
      cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) ((pjJacobiGK hk sd).toFun τ z) := by
  have h := hasSum_coefJ_pjFunGK (k := k) (by omega) sd hτ z
  rw [pjJacobiGK_toFun]
  convert h using 1
  funext nr
  rw [jc_indexOneC (pjJacobiGK hk sd)
    (fun τ hτ z ↦ hasSum_coefJ_pjFunGK (k := k) (by omega) sd hτ z)]

/-- The weight-`(2m − 1/2)` plus cusp form of the Jacobi Poincaré series of a seed `sd`. -/
noncomputable def pjPlusGK (m : ℕ) (hm : 5 ≤ m) (sd : JSeed) :
    PlusCuspForm ((2 * m : ℕ) : ℤ) :=
  toPlusCuspForm (m := m) (by push_cast; ring) (by omega)
    (indexOneC_pjGK_nonpos (k := ((2 * m : ℕ) : ℤ)) (by omega) sd)
    (pjJacobiGK (k := ((2 * m : ℕ) : ℤ)) (by omega) sd)
    fun _ hτ z ↦ hasSum_jc_pjGK (k := ((2 * m : ℕ) : ℤ)) (by omega) sd hτ z

/-- **`P_{(n,r)}^{(2m)} ∈ S⁺_{2m − ½}`**: the plus form of the weight-`2m` Jacobi Poincaré series
of discriminant `N = 4n − r² ≥ 3`. -/
noncomputable def pjPlusK (m : ℕ) (hm : 5 ≤ m) (n r : ℤ) (hN : 3 ≤ 4 * n - r ^ 2) :
    PlusCuspForm ((2 * m : ℕ) : ℤ) :=
  pjPlusGK m hm (seedJ n r hN)

end SlashAndSeriesK

/-! ## Weight-`k` fibre density, theta orthogonality, and fibre unfolding -/

section FibreK

/-- The Petersson density of weight `k` and index `1`: `φ ψ̄ v^k e^{−4πy²/v}`. -/
noncomputable def jdensK (k : ℕ) (φ ψ : ℂ → ℂ → ℂ) (τ z : ℂ) : ℂ :=
  φ τ z * conj (ψ τ z) * ((τ.im ^ k * Real.exp (-(4 * π * z.im ^ 2 / τ.im)) : ℝ) : ℂ)

/-- The weight `v^{2m − ½} / 2 = v^{2m} / (2√v)`. -/
noncomputable def wvK (m : ℕ) (v : ℝ) : ℝ := v ^ (2 * m) / (2 * Real.sqrt v)

theorem wvK_eq (m : ℕ) {v : ℝ} (hv : 0 < v) :
    wvK m v = v ^ ((2 * m : ℝ) - 1 / 2) / 2 := by
  rw [wvK, Real.sqrt_eq_rpow,
    show (2 * (m : ℝ)) - 1 / 2 = (((2 * m : ℕ) : ℝ)) - 1 / 2 by push_cast; ring,
    Real.rpow_sub hv, Real.rpow_natCast]
  field_simp

theorem wvK_nonneg (m : ℕ) (v : ℝ) : 0 ≤ wvK m v := by
  unfold wvK
  rcases le_or_gt v 0 with h | h
  · simp [Real.sqrt_eq_zero'.mpr h]
  · positivity

theorem jdensK_eq_mul_jdens (k : ℕ) (φ ψ : ℂ → ℂ → ℂ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jdensK k φ ψ τ z = ((τ.im ^ ((k : ℤ) - 10) : ℝ) : ℂ) * jdens φ ψ τ z := by
  have hpow : τ.im ^ k = τ.im ^ ((k : ℤ) - 10) * τ.im ^ (10 : ℕ) := by
    rw [← zpow_natCast, ← zpow_natCast τ.im 10, ← zpow_add₀ hτ.ne']
    congr 1; ring
  unfold jdensK jdens
  rw [hpow, Complex.ofReal_mul]
  push_cast
  ring

theorem jdensK_congr_left (k : ℕ) {φ φ' ψ : ℂ → ℂ → ℂ} {τ : ℂ} (h : ∀ z, φ τ z = φ' τ z) :
    jdensK k φ ψ τ = jdensK k φ' ψ τ := by
  funext z
  simp only [jdensK, h z]

theorem fib_const_mul (c : ℂ) (G : ℂ → ℂ) (τ : ℂ) :
    fib (fun w ↦ c * G w) τ = c * fib G τ := by
  unfold fib
  simp_rw [intervalIntegral.integral_const_mul]

theorem fib_jdensK_psiY (k : ℕ) {X0 X1 Y0 Y1 : ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im) :
    fib (jdensK k (psiY X0 X1) (psiY Y0 Y1) τ) τ =
      ((τ.im ^ k / (2 * Real.sqrt τ.im) : ℝ) : ℂ) *
        (X0 τ * conj (Y0 τ) + X1 τ * conj (Y1 τ)) := by
  have heq : jdensK k (psiY X0 X1) (psiY Y0 Y1) τ =
      fun w ↦ ((τ.im ^ ((k : ℤ) - 10) : ℝ) : ℂ) * jdens (psiY X0 X1) (psiY Y0 Y1) τ w :=
    funext fun w ↦ jdensK_eq_mul_jdens k _ _ hτ w
  have hpow : τ.im ^ ((k : ℤ) - 10) * (τ.im ^ (10 : ℕ) / (2 * Real.sqrt τ.im)) =
      τ.im ^ k / (2 * Real.sqrt τ.im) := by
    rw [mul_div_assoc', ← zpow_natCast τ.im 10, ← zpow_add₀ hτ.ne',
      show ((k : ℤ) - 10) + (10 : ℕ) = (k : ℤ) by push_cast; ring, zpow_natCast]
  rw [heq, fib_const_mul, fib_jdens_psiY hτ, ← mul_assoc, ← Complex.ofReal_mul, hpow]

theorem continuous_jdensK (k : ℕ) {φ ψ : ℂ → ℂ → ℂ} {τ : ℂ} (hφ : Continuous (φ τ))
    (hψ : Continuous (ψ τ)) : Continuous (jdensK k φ ψ τ) := by
  unfold jdensK
  refine (hφ.mul (Complex.continuous_conj.comp hψ)).mul
    (Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp ?_)))
  exact ((continuous_const.mul ((Complex.continuous_im).pow 2)).div_const _).neg

theorem latPer_jdensK (k : ℕ) {φ ψ : ℂ → ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im)
    (hφ : ∀ (l n : ℤ) (z : ℂ),
      φ τ (z + l * τ + n) = cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * φ τ z)
    (hψ : ∀ (l n : ℤ) (z : ℂ),
      ψ τ (z + l * τ + n) = cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * ψ τ z) :
    LatPer (jdensK k φ ψ τ) τ := by
  have hp := latPer_jdens hτ hφ hψ
  constructor <;> intro w <;> rw [jdensK_eq_mul_jdens k _ _ hτ, jdensK_eq_mul_jdens k _ _ hτ]
  · rw [hp.1 w]
  · rw [hp.2 w]

theorem jdensK_jslashK (k : ℕ) (g : SL(2, ℤ)) (φ ψ : ℂ → ℂ → ℂ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jdensK k (jslashK k g φ) (jslashK k g ψ) τ z =
      jdensK k φ ψ (jmob g τ) (z / jden g τ) := by
  have hj := jden_ne_zero g hτ
  have hN : 0 < Complex.normSq (jden g τ) := Complex.normSq_pos.mpr hj
  have hτ' := im_jmob_pos g hτ
  have hJ : jden g τ ^ (10 - (k : ℤ)) * conj (jden g τ ^ (10 - (k : ℤ))) =
      ((Complex.normSq (jden g τ) ^ (10 - (k : ℤ)) : ℝ) : ℂ) := by
    rw [map_zpow₀, ← mul_zpow, Complex.mul_conj]
    push_cast; rfl
  have hpow : τ.im ^ ((k : ℤ) - 10) * Complex.normSq (jden g τ) ^ (10 - (k : ℤ)) =
      (jmob g τ).im ^ ((k : ℤ) - 10) := by
    rw [im_jmob, div_zpow, show (10 - (k : ℤ)) = -((k : ℤ) - 10) by ring, zpow_neg,
      div_eq_mul_inv]
  rw [jdensK_eq_mul_jdens k _ _ hτ, jdensK_eq_mul_jdens k _ _ hτ', ← jdens_jslash g φ ψ hτ z]
  unfold jdens
  rw [jslashK_eq_mul_jslash k g φ hτ, jslashK_eq_mul_jslash k g ψ hτ, map_mul]
  calc ((τ.im ^ ((k : ℤ) - 10) : ℝ) : ℂ) *
        (jden g τ ^ (10 - (k : ℤ)) * jslash g φ τ z *
          (conj (jden g τ ^ (10 - (k : ℤ))) * conj (jslash g ψ τ z)) *
          ((τ.im ^ 10 * Real.exp (-(4 * π * z.im ^ 2 / τ.im)) : ℝ) : ℂ))
      = (((τ.im ^ ((k : ℤ) - 10) : ℝ) : ℂ) *
          (jden g τ ^ (10 - (k : ℤ)) * conj (jden g τ ^ (10 - (k : ℤ))))) *
          (jslash g φ τ z * conj (jslash g ψ τ z) *
            ((τ.im ^ 10 * Real.exp (-(4 * π * z.im ^ 2 / τ.im)) : ℝ) : ℂ)) := by ring
    _ = _ := by rw [hJ, ← Complex.ofReal_mul, hpow]

theorem fib_jdensK_jslashK (k : ℕ) (g : SL(2, ℤ)) {φ ψ : ℂ → ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im)
    (hcont : Continuous (jdensK k φ ψ (jmob g τ)))
    (hper : LatPer (jdensK k φ ψ (jmob g τ)) (jmob g τ)) :
    fib (jdensK k (jslashK k g φ) (jslashK k g ψ) τ) τ =
      fib (jdensK k φ ψ (jmob g τ)) (jmob g τ) := by
  rw [← fibInv g τ hτ _ hcont hper]
  unfold fib
  simp_rw [jdensK_jslashK k g φ ψ hτ]

theorem continuous_pjTermGK (k : ℤ) (sd : JSeed) (v : Pairs) {τ : ℂ} (hτ : 0 < τ.im) :
    Continuous (pjTermGK k sd v τ) :=
  continuous_iff_continuousAt.mpr fun z ↦ (differentiableAt_pjTermGK_snd k sd v hτ z).continuousAt

theorem fib_pjTermGK (k : ℕ) (sd : JSeed) {Ψ : ℂ → ℂ → ℂ}
    (hΨ : ∀ g : SL(2, ℤ), JLaw k 1 Ψ g)
    (hΨe : ∀ (l n : ℤ) (τ z : ℂ),
      Ψ τ (z + l * τ + n) = cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * Ψ τ z)
    (hΨc : ∀ τ : ℂ, 0 < τ.im → Continuous (Ψ τ))
    (v : Pairs) {τ : ℂ} (hτ : 0 < τ.im) :
    fib (jdensK k (pjTermGK k sd v) Ψ τ) τ =
      fib (jdensK k sd.f Ψ (jmob (pairLift v) τ)) (jmob (pairLift v) τ) := by
  have hτ' := im_jmob_pos (pairLift v) hτ
  have e : jdensK k (pjTermGK k sd v) Ψ τ =
      jdensK k (jslashK k (pairLift v) sd.f) (jslashK k (pairLift v) Ψ) τ := by
    funext z
    unfold jdensK
    rw [jslashK_eq_self (hΨ _) hτ z]
    rfl
  rw [e]
  exact fib_jdensK_jslashK k _ hτ (continuous_jdensK k (continuous_seedG sd hτ') (hΨc _ hτ'))
    (latPer_jdensK k hτ' (fun l n z ↦ sd.elliptic l n _ z) (fun l n z ↦ hΨe l n _ z))

theorem hasSum_fib_pjFunGK {k : ℕ} (hk : 5 ≤ k) (sd : JSeed) {Ψ : ℂ → ℂ → ℂ}
    (hΨ : ∀ g : SL(2, ℤ), JLaw k 1 Ψ g)
    (hΨe : ∀ (l n : ℤ) (τ z : ℂ),
      Ψ τ (z + l * τ + n) = cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * Ψ τ z)
    (hΨc : ∀ τ : ℂ, 0 < τ.im → Continuous (Ψ τ))
    {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun v : Pairs ↦ fib (jdensK k sd.f Ψ (jmob (pairLift v) τ)) (jmob (pairLift v) τ))
      (fib (jdensK k (pjFunGK k sd) Ψ τ) τ) := by
  have e : (fun v : Pairs ↦ fib (jdensK k sd.f Ψ (jmob (pairLift v) τ)) (jmob (pairLift v) τ)) =
      fun v ↦ fib (jdensK k (pjTermGK k sd v) Ψ τ) τ :=
    funext fun v ↦ (fib_pjTermGK k sd hΨ hΨe hΨc v hτ).symm
  rw [e]
  set S : Set ℂ := (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + p.2 * τ) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hcS : Continuous fun p : ℝ × ℝ ↦ (p.1 : ℂ) + p.2 * τ :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image hcS
  have hK : IsCompact ((fun w : ℂ ↦ (τ, w)) '' S) :=
    hS.image (continuous_const.prodMk continuous_id)
  have hKU : (fun w : ℂ ↦ (τ, w)) '' S ⊆ jDom := by rintro _ ⟨w, _, rfl⟩; exact hτ
  obtain ⟨u, hu, hub⟩ := exists_majorantGK (k := (k : ℤ)) (by omega) sd hK hKU
  set R : ℂ → ℂ := fun w ↦ conj (Ψ τ w) *
    ((τ.im ^ k * Real.exp (-(4 * π * w.im ^ 2 / τ.im)) : ℝ) : ℂ) with hRdef
  have hRc : Continuous R := (Complex.continuous_conj.comp (hΨc τ hτ)).mul
    (Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
      (((continuous_const.mul ((Complex.continuous_im).pow 2)).div_const _).neg))))
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hRc.continuousOn
  have hd : ∀ (φ : ℂ → ℂ → ℂ) w, jdensK k φ Ψ τ w = φ τ w * R w := fun φ w ↦ by
    simp only [jdensK, hRdef]; ring
  refine hasSum_fib_of_bound (u := fun v ↦ u v * M)
    (fun v ↦ continuous_jdensK k (continuous_pjTermGK k sd v hτ) (hΨc τ hτ)) (hu.mul_right M) ?_ ?_
  · intro v a b ha hb
    have hw : (a : ℂ) + b * τ ∈ S := ⟨(a, b), ⟨ha, hb⟩, rfl⟩
    have h1 := hub v (τ, (a : ℂ) + b * τ) ⟨_, hw, rfl⟩
    have h2 := hM _ hw
    rw [hd, norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  · intro a b
    have h := (summable_pjTermGK (k := (k : ℤ)) (by omega) sd hτ
        ((a : ℂ) + b * τ)).hasSum.mul_right (R ((a : ℂ) + b * τ))
    have e2 : jdensK k (pjFunGK k sd) Ψ τ ((a : ℂ) + b * τ) =
        (∑' v : Pairs, pjTermGK k sd v τ ((a : ℂ) + b * τ)) * R ((a : ℂ) + b * τ) := by
      rw [hd, pjFunGK_of_pos k sd hτ]; rfl
    rw [e2]
    convert h using 1
    funext v
    exact hd _ _

theorem pjFunGK_eq_psiY (m : ℕ) (hm : 5 ≤ m) (sd : JSeed) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    pjFunGK ((2 * m : ℕ) : ℤ) sd τ z =
      psiY (pjPlusGK m hm sd).hMu0 (pjPlusGK m hm sd).hMu1 τ z := by
  have h := toJacobiForm_toPlusCuspForm (m := m) (by push_cast; ring) (by omega)
    (indexOneC_pjGK_nonpos (k := ((2 * m : ℕ) : ℤ)) (by omega) sd)
    (pjJacobiGK (k := ((2 * m : ℕ) : ℤ)) (by omega) sd)
    (fun _ hτ z ↦ hasSum_jc_pjGK (k := ((2 * m : ℕ) : ℤ)) (by omega) sd hτ z) hτ z
  rw [← pjJacobiGK_toFun (k := ((2 * m : ℕ) : ℤ)) (by omega) sd, ← h, psiY, thZ_zero, thZ_one]
  rfl

theorem hasSum_pjGK_components {m : ℕ} (hm : 5 ≤ m) {Y0 Y1 : ℂ → ℂ}
    (hΨ : ∀ g : SL(2, ℤ), JLaw ((2 * m : ℕ) : ℤ) 1 (psiY Y0 Y1) g)
    (hΨe : ∀ (l n : ℤ) (τ z : ℂ), psiY Y0 Y1 τ (z + l * τ + n) =
      cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * psiY Y0 Y1 τ z)
    (hΨc : ∀ τ : ℂ, 0 < τ.im → Continuous (psiY Y0 Y1 τ))
    (sd : JSeed) {S0 S1 : ℂ → ℂ}
    (hs : ∀ τ : ℂ, 0 < τ.im → ∀ z, sd.f τ z = psiY S0 S1 τ z) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun v : Pairs ↦ ((wvK m (jmob (pairLift v) τ).im : ℝ) : ℂ) *
        (S0 (jmob (pairLift v) τ) * conj (Y0 (jmob (pairLift v) τ)) +
          S1 (jmob (pairLift v) τ) * conj (Y1 (jmob (pairLift v) τ))))
      ((wvK m τ.im : ℂ) *
        ((pjPlusGK m hm sd).hMu0 τ * conj (Y0 τ) + (pjPlusGK m hm sd).hMu1 τ * conj (Y1 τ))) := by
  have h := hasSum_fib_pjFunGK (k := 2 * m) (by omega) sd hΨ hΨe hΨc hτ
  rw [jdensK_congr_left (2 * m) (fun z ↦ pjFunGK_eq_psiY m hm sd hτ z),
    fib_jdensK_psiY (2 * m) hτ] at h
  unfold wvK
  convert h using 2 with v
  have hτ' := im_jmob_pos (pairLift v) hτ
  rw [jdensK_congr_left (2 * m) (fun z ↦ hs _ hτ' z), fib_jdensK_psiY (2 * m) hτ']

theorem hasSum_pjNK_components {m : ℕ} (hm : 5 ≤ m) {Y0 Y1 : ℂ → ℂ}
    (hΨ : ∀ g : SL(2, ℤ), JLaw ((2 * m : ℕ) : ℤ) 1 (psiY Y0 Y1) g)
    (hΨe : ∀ (l n : ℤ) (τ z : ℂ), psiY Y0 Y1 τ (z + l * τ + n) =
      cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * psiY Y0 Y1 τ z)
    (hΨc : ∀ τ : ℂ, 0 < τ.im → Continuous (psiY Y0 Y1 τ))
    (n r : ℤ) (hN : 3 ≤ 4 * n - r ^ 2) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun v : Pairs ↦ ((wvK m (jmob (pairLift v) τ).im : ℝ) : ℂ) *
        (eN (4 * n - r ^ 2) (jmob (pairLift v) τ) *
          conj (compY r Y0 Y1 (jmob (pairLift v) τ))))
      ((wvK m τ.im : ℂ) * ((pjPlusK m hm n r hN).hMu0 τ * conj (Y0 τ) +
        (pjPlusK m hm n r hN).hMu1 τ * conj (Y1 τ))) := by
  have h := hasSum_pjGK_components hm hΨ hΨe hΨc (seedJ n r hN)
    (fun τ hτ z ↦ seedN_eq_psiY n r hτ z) hτ
  simp only [compY_pair] at h
  exact h

end FibreK

/-! ## Weight-`2m` plus pairs `PlusPairK` and generic adjoint `KDatum.adjPairK` -/

section PlusPairWeightK

/-- The `S`- and `T`-laws of `(h₀, h₁)` in weight `2m − ½` (`λ = 2m − 1`). -/
structure PlusLawsK (m : ℕ) (Y0 Y1 : ℂ → ℂ) : Prop where
  S0 : ∀ τ : ℂ, 0 < τ.im →
    Y0 (-1 / τ) = Complex.sqrt τ ^ (4 * (m : ℤ) - 1) * ((1 + I) / 2) * (Y0 τ + Y1 τ)
  S1 : ∀ τ : ℂ, 0 < τ.im →
    Y1 (-1 / τ) = Complex.sqrt τ ^ (4 * (m : ℤ) - 1) * ((1 + I) / 2) * (Y0 τ - Y1 τ)
  T0 : ∀ τ : ℂ, Y0 (τ + 1) = Y0 τ
  T1 : ∀ τ : ℂ, Y1 (τ + 1) = -I * Y1 τ

theorem PlusLawsK.psiY_S {m : ℕ} {Y0 Y1 : ℂ → ℂ} (h : PlusLawsK m Y0 Y1)
    {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    psiY Y0 Y1 (-1 / τ) (z / τ) =
      τ ^ ((2 * m : ℕ) : ℤ) * cexp (2 * π * I * ((1 : ℤ) : ℂ) * (z ^ 2 / τ)) *
        psiY Y0 Y1 τ z := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hs0 : Complex.sqrt τ ≠ 0 := fun h ↦ hτ0 (by rw [← csqrt_sq' hτ0, h]; ring)
  have hbr := cpow_half_mul_one_add_I hτ
  have hpow : Complex.sqrt τ ^ (4 * (m : ℤ) - 1) * Complex.sqrt τ = τ ^ ((2 * m : ℕ) : ℤ) := by
    rw [← zpow_add_one₀ hs0, show 4 * (m : ℤ) - 1 + 1 = 2 * ((2 * m : ℕ) : ℤ) by push_cast; ring,
      zpow_mul, zpow_two, ← sq, csqrt_sq' hτ0]
  unfold psiY
  rw [thZ_zero, thZ_one, h.S0 τ hτ, h.S1 τ hτ, thetaMu0_S hτ, thetaMu1_S hτ, Int.cast_one,
    mul_one]
  linear_combination (Complex.sqrt τ ^ (4 * (m : ℤ) - 1) * cexp (2 * π * I * (z ^ 2 / τ)) *
      (Y0 τ * thetaMu0 τ z + Y1 τ * thetaMu1 τ z)) * hbr +
    (cexp (2 * π * I * (z ^ 2 / τ)) * (Y0 τ * thetaMu0 τ z + Y1 τ * thetaMu1 τ z)) * hpow

theorem PlusLawsK.psiY_T {m : ℕ} {Y0 Y1 : ℂ → ℂ} (h : PlusLawsK m Y0 Y1) (τ z : ℂ) :
    psiY Y0 Y1 (τ + 1) z = psiY Y0 Y1 τ z := by
  unfold psiY
  rw [thZ_zero, thZ_one, h.T0, h.T1, thetaMu0_T, thetaMu1_T]
  linear_combination (-(Y1 τ * thetaMu1 τ z)) * I_sq

theorem PlusLawsK.jLaw {m : ℕ} {Y0 Y1 : ℂ → ℂ} (h : PlusLawsK m Y0 Y1) (g : SL(2, ℤ)) :
    JLaw ((2 * m : ℕ) : ℤ) 1 (psiY Y0 Y1) g :=
  jLaw_of_S_T (fun _ hτ z ↦ h.psiY_S hτ z) (fun τ _ z ↦ h.psiY_T τ z) g

/-- The weight-`(2m − ½)` Petersson density `(|Y₀|² + |Y₁|²) v^{2m − ½}`. -/
noncomputable def nYK (m : ℕ) (Y0 Y1 : ℂ → ℂ) (τ : ℍ) : ℝ :=
  (‖Y0 τ‖ ^ 2 + ‖Y1 τ‖ ^ 2) * τ.im ^ ((2 * m : ℝ) - 1 / 2)

theorem nYK_nonneg (m : ℕ) (Y0 Y1 : ℂ → ℂ) (τ : ℍ) : 0 ≤ nYK m Y0 Y1 τ := by
  have := τ.im_pos
  unfold nYK
  positivity

theorem PlusLawsK.nYK_T {m : ℕ} {Y0 Y1 : ℂ → ℂ} (h : PlusLawsK m Y0 Y1) (τ : ℍ) :
    nYK m Y0 Y1 (ModularGroup.T • τ) = nYK m Y0 Y1 τ := by
  unfold nYK
  rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.vadd_im, UpperHalfPlane.coe_vadd]
  push_cast
  rw [add_comm (1 : ℂ), h.T0, h.T1, norm_mul, norm_neg, norm_I, one_mul]

theorem PlusLawsK.nYK_S {m : ℕ} {Y0 Y1 : ℂ → ℂ} (h : PlusLawsK m Y0 Y1) (τ : ℍ) :
    nYK m Y0 Y1 (ModularGroup.S • τ) = nYK m Y0 Y1 τ := by
  have hτ : 0 < (τ : ℂ).im := τ.im_pos
  have hτ0 : (τ : ℂ) ≠ 0 := fun h ↦ by simp [h] at hτ
  set N := ‖(τ : ℂ)‖ with hN
  have hNpos : 0 < N := norm_pos_iff.mpr hτ0
  have hc : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, inv_neg, neg_div, one_div]
  have hi : (ModularGroup.S • τ).im = τ.im / N ^ 2 := by
    rw [← UpperHalfPlane.coe_im, hc, hN, ← Complex.normSq_eq_norm_sq, neg_div, one_div, neg_im,
      inv_im, neg_div, neg_neg, UpperHalfPlane.coe_im]
  have hs : ‖Complex.sqrt τ‖ ^ 2 = N := by rw [← norm_pow, Complex.sq_sqrt]
  have hz : ‖Complex.sqrt τ ^ (4 * (m : ℤ) - 1)‖ ^ 2 = N ^ (4 * (m : ℤ) - 1) := by
    rw [norm_zpow, sq, ← mul_zpow, ← sq, hs]
  have hI : ‖(1 + I) / 2‖ ^ 2 = 1 / 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
  have hr : (τ.im / N ^ 2) ^ ((2 * m : ℝ) - 1 / 2) =
      τ.im ^ ((2 * m : ℝ) - 1 / 2) / N ^ (4 * (m : ℤ) - 1) := by
    rw [Real.div_rpow τ.im_pos.le (sq_nonneg N), ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
      show ((2 : ℕ) : ℝ) * ((2 * (m : ℝ)) - 1 / 2) = ((4 * (m : ℤ) - 1 : ℤ) : ℝ) by
        push_cast; ring, Real.rpow_intCast]
  have hNn : 0 < N ^ (4 * (m : ℤ) - 1) := zpow_pos hNpos _
  have hpar : ‖Y0 τ + Y1 τ‖ ^ 2 + ‖Y0 τ - Y1 τ‖ ^ 2 = 2 * (‖Y0 τ‖ ^ 2 + ‖Y1 τ‖ ^ 2) := by
    rw [sq, sq, sq, sq]; linarith [parallelogram_law_with_norm ℝ (Y0 τ) (Y1 τ)]
  unfold nYK
  rw [hc, hi, h.S0 _ hτ, h.S1 _ hτ, hr, norm_mul, norm_mul, norm_mul, norm_mul,
    mul_pow, mul_pow, mul_pow, mul_pow, hz, hI]
  field_simp
  linear_combination hpar

theorem PlusLawsK.nYK_smul {m : ℕ} {Y0 Y1 : ℂ → ℂ} (h : PlusLawsK m Y0 Y1) (g : SL(2, ℤ))
    (τ : ℍ) : nYK m Y0 Y1 (g • τ) = nYK m Y0 Y1 τ := by
  have hle : Subgroup.closure {ModularGroup.S, ModularGroup.T} ≤
      invariantSubgroup (nYK m Y0 Y1) := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact h.nYK_S
    · exact h.nYK_T
  rw [SpecialLinearGroup.SL2Z_generators] at hle
  exact hle (Subgroup.mem_top g) τ

theorem PlusLawsK.exists_bound {m : ℕ} {Y0 Y1 : ℂ → ℂ} (h : PlusLawsK m Y0 Y1)
    (hc : Continuous (nYK m Y0 Y1))
    (hO : nYK m Y0 Y1 =O[UpperHalfPlane.atImInfty] fun τ ↦ τ.im ^ (0 : ℝ)) :
    ∃ P, ∀ τ : ℍ, nYK m Y0 Y1 τ ≤ P := by
  obtain ⟨C, hC⟩ := ModularGroup.exists_bound_of_invariant_of_isBigO hc le_rfl hO h.nYK_smul
  refine ⟨C, fun τ ↦ ?_⟩
  have := hC τ
  rwa [Real.rpow_zero, mul_one, Real.norm_of_nonneg (nYK_nonneg m _ _ τ)] at this

/-- A weight-`(2m − ½)` plus-space pair `(Y₀, Y₁)` with the `SL₂(ℤ)` laws, continuity of `Y₀`,
and bounded Petersson density `(|Y₀|² + |Y₁|²) v^{2m − ½}`. -/
structure PlusPairK (m : ℕ) where
  Y0 : ℂ → ℂ
  Y1 : ℂ → ℂ
  laws : PlusLawsK m Y0 Y1
  cont0 : Continuous fun τ : ℍ ↦ Y0 τ
  bdd : ∃ P, ∀ τ : ℍ, nYK m Y0 Y1 τ ≤ P

theorem plusLawsK_ofPlus {m : ℕ} (H : PlusCuspForm ((2 * m : ℕ) : ℤ)) :
    PlusLawsK m H.hMu0 H.hMu1 where
  S0 τ hτ := by
    have h := H.hMu0_S ⟨m, by omega⟩ hτ
    rwa [show 2 * ((2 * m : ℕ) : ℤ) - 1 = 4 * (m : ℤ) - 1 by push_cast; ring] at h
  S1 τ hτ := by
    have h := H.hMu1_S ⟨m, by omega⟩ hτ
    rwa [show 2 * ((2 * m : ℕ) : ℤ) - 1 = 4 * (m : ℤ) - 1 by push_cast; ring] at h
  T0 := H.hMu0_T
  T1 := H.hMu1_T

/-- The components of any weight-`(2m − ½)` plus cusp form as a `PlusPairK m`. -/
noncomputable def PlusPairK.ofPlus {m : ℕ} (H : PlusCuspForm ((2 * m : ℕ) : ℤ)) :
    PlusPairK m where
  Y0 := H.hMu0
  Y1 := H.hMu1
  laws := plusLawsK_ofPlus H
  cont0 := continuous_hMu0 H
  bdd := by
    obtain ⟨P, hP⟩ := exists_bound_petNorm H ⟨m, by omega⟩
    refine ⟨P, fun τ ↦ ?_⟩
    have h := hP τ
    unfold petNorm at h
    unfold nYK
    rwa [show (((2 * m : ℕ) : ℤ) : ℝ) - 1 / 2 = (2 * m : ℝ) - 1 / 2 by push_cast; ring] at h

end PlusPairWeightK

/-! ## Generic adjoint `KDatum.adjPairK` at weight `2m` (`λ = 2m − 1`) -/

namespace KDatum

variable (T : KDatum)

/-- `∫_{𝒟ᵒ} √v K_μ(τ, z) f(z) y^{2λ} dμ(z)` on `ℂ`; on `ℍ` it equals `T.adjMu lam μ f`. -/
noncomputable def adjCK (lam : ℕ) {k : ℤ} (f : CuspForm 𝒮ℒ k) (μ : ℤ) (τ : ℂ) : ℂ :=
  ∫ z in ModularGroup.fdo, T.twKerVD lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)

theorem adjCK_coe (lam : ℕ) {k : ℤ} (f : CuspForm 𝒮ℒ k) (μ : ℤ) (τ : ℍ) :
    T.adjCK lam f μ τ = T.adjMu lam μ f τ := rfl

theorem exists_adjCK_integrand_bound (lam : ℕ) {k : ℤ} (hk : 0 ≤ k) (f : CuspForm 𝒮ℒ k)
    {v₀ : ℝ} (hv₀ : 0 < v₀) :
    ∃ B, 0 ≤ B ∧ ∀ (μ : ℤ) (τ : ℂ), v₀ ≤ (τ / T.t).im → ∀ z ∈ ModularGroup.fdo,
      ‖T.twKerD lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)‖ ≤ B := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_cuspForm_le_exp hk f
  refine ⟨(lam.factorial : ℝ) * Real.exp (4 / (π * v₀)) * (12 + 488 / (π * v₀)) ^ 3 * C *
    ((Nat.factorial (2 * lam + 6) : ℝ) / (2 * π) ^ (2 * lam + 6)), by positivity,
    fun μ τ hτ z hz ↦ ?_⟩
  obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
  have hK := T.norm_twKerD_le_kerCv lam μ hv₀ hτ hx hy
  have hb := kerCv_mul_norm_le f lam hv₀ hC0 hC hy
  have hy0 := z.im_pos
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc ‖T.twKerD lam μ τ z‖ * ‖f z‖ * z.im ^ (2 * lam)
      ≤ kerCv v₀ lam z.im * ‖f z‖ * z.im ^ (2 * lam) := by gcongr
    _ ≤ _ := hb

theorem integrableOn_adjCK (lam : ℕ) {k : ℤ} (hk : 0 ≤ k) (f : CuspForm 𝒮ℒ k) (μ : ℤ)
    {τ : ℂ} (hτ : 0 < τ.im) :
    IntegrableOn (fun z ↦ T.twKerVD lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ))
      ModularGroup.fdo volume := by
  have ht : (0 : ℝ) < T.t := Nat.cast_pos.mpr T.t_pos
  obtain ⟨B, hB0, hB⟩ := T.exists_adjCK_integrand_bound lam hk f (v₀ := τ.im / T.t) (by positivity)
  have hcont : Continuous fun z : ℍ ↦
      T.twKerVD lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ) :=
    (((T.continuous_twKerVD_prod lam μ).comp
      ((continuous_const (y := (⟨τ, hτ⟩ : ℍ))).prodMk continuous_id)).mul
      (continuous_cuspForm f)).mul
      (Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow _))
  refine Measure.integrableOn_of_bounded (M := Real.sqrt τ.im * B) volume_fdo_ne_top
    hcont.aestronglyMeasurable ?_
  refine (ae_restrict_iff' ModularGroup.isOpen_fdo.measurableSet).mpr
    (Eventually.of_forall fun z hz ↦ ?_)
  have h := hB μ τ (by rw [div_natCast_im]) z hz
  have e : T.twKerVD lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ) =
      (Real.sqrt τ.im : ℂ) * (T.twKerD lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)) := by
    unfold KDatum.twKerVD; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

theorem adjCK_T (lam : ℕ) {k : ℤ} (f : CuspForm 𝒮ℒ k) (μ : ℤ) (τ : ℂ) :
    T.adjCK lam f μ (τ + 1) = cexp (-(π * I * μ / 2)) * T.adjCK lam f μ τ := by
  unfold adjCK
  rw [← integral_const_mul]
  congr 1
  funext z
  rw [T.twKerVD_T]
  ring

theorem adjCK_S (m : ℕ) (hm : 1 ≤ m) {k : ℤ} (hk : 0 ≤ k) (f : CuspForm 𝒮ℒ k) (μ : ℤ)
    (hμ : μ = 0 ∨ μ = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    T.adjCK (2 * m - 1) f μ (-1 / τ) =
      Complex.sqrt τ ^ (4 * (m : ℤ) - 1) * ((1 + I) / 2) *
        (T.adjCK (2 * m - 1) f 0 τ + (1 - 2 * (μ : ℂ)) * T.adjCK (2 * m - 1) f 1 τ) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hs0 : Complex.sqrt τ ≠ 0 := fun h ↦ hτ0 (by rw [← csqrt_sq' hτ0, h]; ring)
  have hpow : Complex.sqrt τ ^ (4 * (m : ℤ) - 1) = τ ^ (2 * m - 1) * Complex.sqrt τ := by
    have h4 : 4 * (m : ℤ) - 1 = ((2 * (2 * m - 1) : ℕ) : ℤ) + 1 := by omega
    rw [h4, zpow_add₀ hs0, zpow_natCast, zpow_one, pow_mul, csqrt_sq' hτ0]
  have i0 := T.integrableOn_adjCK (2 * m - 1) hk f 0 hτ
  have i1 := T.integrableOn_adjCK (2 * m - 1) hk f 1 hτ
  have e : ∀ z : ℍ, T.twKerVD (2 * m - 1) μ (-1 / τ) z * f z *
        ((z.im ^ (2 * (2 * m - 1)) : ℝ) : ℂ) =
      Complex.sqrt τ ^ (4 * (m : ℤ) - 1) * ((1 + I) / 2) *
        (T.twKerVD (2 * m - 1) 0 τ z * f z * ((z.im ^ (2 * (2 * m - 1)) : ℝ) : ℂ) +
          (1 - 2 * (μ : ℂ)) *
            (T.twKerVD (2 * m - 1) 1 τ z * f z * ((z.im ^ (2 * (2 * m - 1)) : ℝ) : ℂ))) := by
    intro z
    rw [T.twKerVD_S hτ z (2 * m - 1) μ hμ, hpow]
    ring
  unfold adjCK
  simp only [e]
  rw [integral_const_mul, integral_add i0 (i1.const_mul _), integral_const_mul]

theorem plusLawsK_adjCK (m : ℕ) (hm : 1 ≤ m) {k : ℤ} (hk : 0 ≤ k) (f : CuspForm 𝒮ℒ k) :
    PlusLawsK m (T.adjCK (2 * m - 1) f 0) (T.adjCK (2 * m - 1) f 1) where
  S0 τ hτ := by rw [T.adjCK_S m hm hk f 0 (.inl rfl) hτ]; push_cast; ring
  S1 τ hτ := by rw [T.adjCK_S m hm hk f 1 (.inr rfl) hτ]; push_cast; ring
  T0 τ := by rw [T.adjCK_T]; simp
  T1 τ := by
    rw [T.adjCK_T, show -(π * I * ((1 : ℤ) : ℂ) / 2) = -π / 2 * I by push_cast; ring,
      Complex.exp_neg_pi_div_two_mul_I]

theorem continuous_twKerVD_leftK (lam : ℕ) (μ : ℤ) (z : ℍ) :
    Continuous fun τ : ℍ ↦ T.twKerVD lam μ τ z := by
  have h := (T.continuous_twKerVD_prod lam μ).comp
    ((continuous_id (X := ℍ)).prodMk (continuous_const (X := ℍ) (y := z)))
  exact h

theorem continuous_adjCK (lam : ℕ) {k : ℤ} (hk : 0 ≤ k) (f : CuspForm 𝒮ℒ k) (μ : ℤ) :
    Continuous fun τ : ℍ ↦ T.adjCK lam f μ τ := by
  refine continuous_iff_continuousAt.mpr fun τ₀ ↦ ?_
  have hv := τ₀.im_pos
  have ht : (0 : ℝ) < T.t := Nat.cast_pos.mpr T.t_pos
  obtain ⟨B, hB0, hB⟩ := T.exists_adjCK_integrand_bound lam hk f (v₀ := τ₀.im / (2 * T.t))
    (by positivity)
  have hU : {τ : ℍ | τ₀.im / 2 < τ.im ∧ τ.im < 2 * τ₀.im} ∈ 𝓝 τ₀ :=
    ((isOpen_lt continuous_const UpperHalfPlane.continuous_im).inter
      (isOpen_lt UpperHalfPlane.continuous_im continuous_const)).mem_nhds
      ⟨show τ₀.im / 2 < τ₀.im by linarith, show τ₀.im < 2 * τ₀.im by linarith⟩
  have hmeas : MeasurableSet ModularGroup.fdo := ModularGroup.isOpen_fdo.measurableSet
  have : IsFiniteMeasure (volume.restrict ModularGroup.fdo) :=
    isFiniteMeasure_restrict.mpr volume_fdo_ne_top
  show ContinuousAt (fun τ : ℍ ↦ ∫ z in ModularGroup.fdo,
    T.twKerVD lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)) τ₀
  refine continuousAt_of_dominated (bound := fun _ ↦ Real.sqrt (2 * τ₀.im) * B) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun τ ↦
      (T.integrableOn_adjCK lam hk f μ τ.im_pos).aestronglyMeasurable
  · filter_upwards [hU] with τ hτ
    refine (ae_restrict_iff' hmeas).mpr (Eventually.of_forall fun z hz ↦ ?_)
    have hτ' : τ₀.im / (2 * (T.t : ℝ)) ≤ ((τ : ℂ) / T.t).im := by
      rw [div_natCast_im, UpperHalfPlane.coe_im, div_le_div_iff₀ (by positivity) ht]
      nlinarith [hτ.1]
    have h := hB μ τ hτ' z hz
    have e : T.twKerVD lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ) =
        (Real.sqrt τ.im : ℂ) * (T.twKerD lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)) := by
      unfold KDatum.twKerVD; simp; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (Real.sqrt_le_sqrt (by linarith [hτ.2])) h (norm_nonneg _) (Real.sqrt_nonneg _)
  · exact Eventually.of_forall fun z ↦
      (((T.continuous_twKerVD_leftK lam μ z).mul continuous_const).mul
        continuous_const).continuousAt

theorem continuous_nYK_adjCK (m : ℕ) {k : ℤ} (hk : 0 ≤ k) (f : CuspForm 𝒮ℒ k) :
    Continuous (nYK m (T.adjCK (2 * m - 1) f 0) (T.adjCK (2 * m - 1) f 1)) := by
  unfold nYK
  exact (((T.continuous_adjCK (2 * m - 1) hk f 0).norm.pow 2).add
      ((T.continuous_adjCK (2 * m - 1) hk f 1).norm.pow 2)).mul
    (UpperHalfPlane.continuous_im.rpow_const fun τ ↦ .inl τ.im_ne_zero)

theorem isBigO_nYK_adjCK (m : ℕ) (hm : 1 ≤ m) {k : ℤ} (hk : 0 ≤ k) (f : CuspForm 𝒮ℒ k) :
    nYK m (T.adjCK (2 * m - 1) f 0) (T.adjCK (2 * m - 1) f 1) =O[UpperHalfPlane.atImInfty]
      fun τ ↦ τ.im ^ (0 : ℝ) := by
  have ht : (0 : ℝ) < T.t := Nat.cast_pos.mpr T.t_pos
  have hlam : 2 * m - 1 ≠ 0 := by omega
  obtain ⟨D0, hD0, h0⟩ := T.exists_norm_adjMu_le_exp (2 * m - 1) hlam 0 hk f
  obtain ⟨D1, hD1, h1⟩ := T.exists_norm_adjMu_le_exp (2 * m - 1) hlam 1 hk f
  refine Asymptotics.IsBigO.of_bound
    ((D0 ^ 2 + D1 ^ 2) * Real.exp (π / T.t) *
      ((Nat.factorial (2 * m + 1) : ℝ) / (π / T.t) ^ (2 * m + 1))) ?_
  have hev : ∀ᶠ τ : ℍ in UpperHalfPlane.atImInfty, 1 ≤ τ.im :=
    (UpperHalfPlane.atImInfty_mem _).mpr ⟨1, fun z hz ↦ hz⟩
  filter_upwards [hev] with τ hτ
  have hv0 : 0 < τ.im := τ.im_pos
  have a0 : ‖T.adjCK (2 * m - 1) f 0 τ‖ ≤
      D0 * (Real.sqrt τ.im * Real.exp (-(π * (τ.im - 1) / (2 * T.t)))) := h0 τ hτ
  have a1 : ‖T.adjCK (2 * m - 1) f 1 τ‖ ≤
      D1 * (Real.sqrt τ.im * Real.exp (-(π * (τ.im - 1) / (2 * T.t)))) := h1 τ hτ
  have hsq : (Real.sqrt τ.im * Real.exp (-(π * (τ.im - 1) / (2 * T.t)))) ^ 2 =
      τ.im * (Real.exp (π / T.t) * Real.exp (-(π / T.t * τ.im))) := by
    rw [mul_pow, Real.sq_sqrt hv0.le, sq, ← Real.exp_add, ← Real.exp_add]
    congr 2; field_simp; ring
  have hE : 0 ≤ τ.im * (Real.exp (π / T.t) * Real.exp (-(π / T.t * τ.im))) := by positivity
  have b0 : ‖T.adjCK (2 * m - 1) f 0 τ‖ ^ 2 ≤ D0 ^ 2 *
      (τ.im * (Real.exp (π / T.t) * Real.exp (-(π / T.t * τ.im)))) := by
    rw [← hsq, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) a0 2
  have b1 : ‖T.adjCK (2 * m - 1) f 1 τ‖ ^ 2 ≤ D1 ^ 2 *
      (τ.im * (Real.exp (π / T.t) * Real.exp (-(π / T.t * τ.im)))) := by
    rw [← hsq, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) a1 2
  have hr : τ.im ^ ((2 * m : ℝ) - 1 / 2) ≤ τ.im ^ (2 * m) := by
    have := Real.rpow_le_rpow_of_exponent_le hτ
      (show (2 * (m : ℝ)) - 1 / 2 ≤ ((2 * m : ℕ) : ℝ) by push_cast; linarith)
    rwa [Real.rpow_natCast] at this
  have hs0 : 0 ≤ τ.im ^ ((2 * m : ℝ) - 1 / 2) := Real.rpow_nonneg hv0.le _
  have hp := pow_mul_exp_neg_le (2 * m + 1) (ε := π / T.t) (x := τ.im) (by positivity) hv0.le
  rw [Real.rpow_zero, norm_one, mul_one, Real.norm_of_nonneg (nYK_nonneg m _ _ τ)]
  unfold nYK
  calc (‖T.adjCK (2 * m - 1) f 0 τ‖ ^ 2 + ‖T.adjCK (2 * m - 1) f 1 τ‖ ^ 2) *
        τ.im ^ ((2 * m : ℝ) - 1 / 2)
      ≤ (D0 ^ 2 * (τ.im * (Real.exp (π / T.t) * Real.exp (-(π / T.t * τ.im)))) +
          D1 ^ 2 * (τ.im * (Real.exp (π / T.t) * Real.exp (-(π / T.t * τ.im))))) *
          τ.im ^ (2 * m) :=
        mul_le_mul (add_le_add b0 b1) hr hs0
          (add_nonneg (mul_nonneg (sq_nonneg _) hE) (mul_nonneg (sq_nonneg _) hE))
    _ = (D0 ^ 2 + D1 ^ 2) * Real.exp (π / T.t) *
          (τ.im ^ (2 * m + 1) * Real.exp (-(π / T.t * τ.im))) := by
        rw [pow_succ]; ring
    _ ≤ (D0 ^ 2 + D1 ^ 2) * Real.exp (π / T.t) *
          ((Nat.factorial (2 * m + 1) : ℝ) / (π / T.t) ^ (2 * m + 1)) :=
        mul_le_mul_of_nonneg_left hp (by positivity)

/-- **`Φ*_T(f)` as a `PlusPairK m`**, for any `KDatum T`, `m ≥ 3`, and level-one cusp form
`f : CuspForm 𝒮ℒ (2 * (2 * m - 1))`. -/
noncomputable def adjPairK (m : ℕ) (hm : 3 ≤ m)
    (f : CuspForm 𝒮ℒ ((2 * (2 * m - 1) : ℕ) : ℤ)) : PlusPairK m where
  Y0 := T.adjCK (2 * m - 1) f 0
  Y1 := T.adjCK (2 * m - 1) f 1
  laws := T.plusLawsK_adjCK m (by omega) (by positivity) f
  cont0 := T.continuous_adjCK (2 * m - 1) (by positivity) f 0
  bdd := (T.plusLawsK_adjCK m (by omega) (by positivity) f).exists_bound
    (T.continuous_nYK_adjCK m (by positivity) f)
    (T.isBigO_nYK_adjCK m (by omega) (by positivity) f)

end KDatum

/-! ## Unfolded pairing and strip integral at weight `2m` -/

section UnfoldK

/-- `e(Nτ/4) Ȳ_μ(τ)` has period `1` for any `PlusLawsK m` pair. -/
theorem eN_mul_conj_add_oneK {m : ℕ} {Y0 Y1 : ℂ → ℂ} (h : PlusLawsK m Y0 Y1) (n r : ℤ) (τ : ℂ) :
    eN (4 * n - r ^ 2) (τ + 1) * conj (compY r Y0 Y1 (τ + 1)) =
      eN (4 * n - r ^ 2) τ * conj (compY r Y0 Y1 τ) := by
  rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have he : Even (k + k) := ⟨k, rfl⟩
    have hc : ∀ τ, compY (k + k) Y0 Y1 τ = Y0 τ := fun τ ↦ by simp only [compY, he, ↓reduceIte]
    have hE : eN (4 * n - (k + k) ^ 2) (τ + 1) = eN (4 * n - (k + k) ^ 2) τ := by
      unfold eN
      have e : 2 * π * I * (((4 * n - (k + k) ^ 2 : ℤ) : ℂ) * (τ + 1) / 4) =
          2 * π * I * (((4 * n - (k + k) ^ 2 : ℤ) : ℂ) * τ / 4) +
            ((n - k ^ 2 : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
      rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hc, hc, h.T0, hE]
  · have hne : ¬Even (2 * k + 1) := Int.not_even_iff_odd.mpr ⟨k, rfl⟩
    have hc : ∀ τ, compY (2 * k + 1) Y0 Y1 τ = Y1 τ := fun τ ↦ by
      simp only [compY, hne, ↓reduceIte]
    set A := cexp (2 * π * I * (((4 * n - (2 * k + 1) ^ 2 : ℤ) : ℂ) * τ / 4))
    have hE : eN (4 * n - (2 * k + 1) ^ 2) (τ + 1) = A * -I := by
      unfold eN
      have e : 2 * π * I * (((4 * n - (2 * k + 1) ^ 2 : ℤ) : ℂ) * (τ + 1) / 4) =
          2 * π * I * (((4 * n - (2 * k + 1) ^ 2 : ℤ) : ℂ) * τ / 4) +
            ((n - k ^ 2 - k : ℤ) : ℂ) * (2 * π * I) + -π / 2 * I := by push_cast; ring
      rw [e, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        Complex.exp_neg_pi_div_two_mul_I]
    have hE0 : eN (4 * n - (2 * k + 1) ^ 2) τ = A := rfl
    rw [hc, hc, h.T1, map_mul, map_neg, Complex.conj_I, hE, hE0]
    linear_combination (-(A * conj (Y1 τ))) * I_sq

/-- `F(τ) = (v^{2m − ½} / 2) e(Nτ/4) \overline{Y_μ(τ)}`. -/
noncomputable def uFNK {m : ℕ} (Y : PlusPairK m) (n r : ℤ) (τ : ℍ) : ℂ :=
  (wvK m τ.im : ℂ) * (eN (4 * n - r ^ 2) τ * conj (compY r Y.Y0 Y.Y1 τ))

/-- `W(τ) = (v^{2m − ½} / 2) (P₀ Ȳ₀ + P₁ Ȳ₁)(τ)` for `P = P_{(n,r)}^{(2m)}`. -/
noncomputable def uWNK {m : ℕ} (hm : 5 ≤ m) (Y : PlusPairK m) (n r : ℤ)
    (hN : 3 ≤ 4 * n - r ^ 2) (τ : ℍ) : ℂ :=
  (wvK m τ.im : ℂ) * ((pjPlusK m hm n r hN).hMu0 τ * conj (Y.Y0 τ) +
    (pjPlusK m hm n r hN).hMu1 τ * conj (Y.Y1 τ))

theorem uWNK_eq_mul_rpow {m : ℕ} (hm : 5 ≤ m) (Y : PlusPairK m) (n r : ℤ)
    (hN : 3 ≤ 4 * n - r ^ 2) (τ : ℍ) :
    uWNK hm Y n r hN τ = ((pjPlusK m hm n r hN).hMu0 τ * conj (Y.Y0 τ) +
        (pjPlusK m hm n r hN).hMu1 τ * conj (Y.Y1 τ)) *
      (((τ.im ^ ((2 * m : ℝ) - 1 / 2) / 2 : ℝ) : ℂ)) := by
  unfold uWNK
  rw [wvK_eq m τ.im_pos]
  ring

theorem uFNK_vadd {m : ℕ} (Y : PlusPairK m) (n r : ℤ) (j : ℤ) (z : ℍ) :
    uFNK Y n r ((j : ℝ) +ᵥ z) = uFNK Y n r z := by
  have hc : (((j : ℝ) +ᵥ z : ℍ) : ℂ) = z + j := by
    rw [UpperHalfPlane.coe_vadd]; push_cast; ring
  have him : ((j : ℝ) +ᵥ z : ℍ).im = z.im := by
    rw [← UpperHalfPlane.coe_im, hc]; simp
  have hP : Function.Periodic
      (fun τ : ℂ ↦ eN (4 * n - r ^ 2) τ * conj (compY r Y.Y0 Y.Y1 τ)) 1 :=
    fun τ ↦ eN_mul_conj_add_oneK Y.laws n r τ
  have h := hP.int_mul j (z : ℂ)
  simp only [mul_one] at h
  unfold uFNK
  rw [him, hc, h]

theorem hasSum_uFNK {m : ℕ} (hm : 5 ≤ m) (Y : PlusPairK m) (n r : ℤ) (hN : 3 ≤ 4 * n - r ^ 2)
    (z : ℍ) : HasSum (fun v : Pairs ↦ uFNK Y n r (pairLift v • z)) (uWNK hm Y n r hN z) := by
  have h := hasSum_pjNK_components hm Y.laws.jLaw (psiY_elliptic Y.Y0 Y.Y1)
    (fun _ hτ ↦ continuous_psiY Y.Y0 Y.Y1 hτ) n r hN z.im_pos
  convert h using 2 with v
  · unfold uFNK
    rw [← UpperHalfPlane.coe_im, coe_smul_eq_jmob]
  · rfl

theorem tsum_uFNK {m : ℕ} (hm : 5 ≤ m) (Y : PlusPairK m) (n r : ℤ) (hN : 3 ≤ 4 * n - r ^ 2)
    (z : ℍ) :
    ∑' q : PSL(2, ℤ) ⧸ GammaInf, uFNK Y n r ((q.out : PSL(2, ℤ))⁻¹ • z) =
      uWNK hm Y n r hN z / 2 := by
  have h := hasSum_uFNK hm Y n r hN z
  have hs : Summable fun v : Pairs ↦ uFNK Y n r (((cosetOfPair v).out : PSL(2, ℤ))⁻¹ • z) := by
    simp only [out_inv_smul_cosetOfPair (uFNK_vadd Y n r)]
    exact h.summable
  have e := tsum_cosetOfPair_complex (fun q ↦ uFNK Y n r ((q.out : PSL(2, ℤ))⁻¹ • z)) hs
  simp only [out_inv_smul_cosetOfPair (uFNK_vadd Y n r)] at e
  rw [h.tsum_eq] at e
  rw [e]
  ring

theorem continuous_uFNK {m : ℕ} {Y : PlusPairK m} {n r : ℤ}
    (hc : Continuous fun τ : ℍ ↦ compY r Y.Y0 Y.Y1 τ) : Continuous (uFNK Y n r) := by
  have hi := UpperHalfPlane.continuous_im
  have hcoe := UpperHalfPlane.continuous_coe
  have hw : Continuous fun τ : ℍ ↦ wvK m τ.im := by
    unfold wvK
    exact (hi.pow (2 * m)).div (continuous_const.mul (Real.continuous_sqrt.comp hi)) fun τ ↦
      mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr τ.im_pos).ne'
  unfold uFNK eN
  fun_prop

theorem rpow_two_mul_sub_nine_half_le {m : ℕ} (hm : 5 ≤ m) {v : ℝ} (hv : 0 < v) :
    v ^ ((2 * m : ℝ) - 9 / 2) ≤ 1 + v ^ (2 * m - 4) := by
  have hmR : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hexp0 : (0 : ℝ) ≤ (2 * m : ℝ) - 9 / 2 := by linarith
  have hexp1 : (2 * m : ℝ) - 9 / 2 ≤ ((2 * m - 4 : ℕ) : ℝ) := by
    have : ((2 * m - 4 : ℕ) : ℝ) = (2 * m : ℝ) - 4 := by
      rw [Nat.cast_sub (by omega)]
      push_cast; ring
    linarith
  rcases le_or_gt v 1 with h | h
  · have h1 := Real.rpow_le_one hv.le h hexp0
    have : 0 ≤ v ^ (2 * m - 4) := by positivity
    linarith
  · have h1 : v ^ ((2 * m : ℝ) - 9 / 2) ≤ v ^ ((2 * m - 4 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h.le hexp1
    rw [Real.rpow_natCast] at h1
    linarith

theorem exists_norm_uFNK_le {m : ℕ} (hm : 5 ≤ m) {Y : PlusPairK m} {n r : ℤ}
    (hN : 3 ≤ 4 * n - r ^ 2) :
    ∃ K, 0 ≤ K ∧ ∀ τ : ℍ, ‖uFNK Y n r τ‖ ≤ K * (τ.im ^ 2 * Real.exp (-(π * τ.im))) := by
  obtain ⟨P, hP⟩ := Y.bdd
  have hP0 : 0 ≤ P := (nYK_nonneg m _ _ UpperHalfPlane.I).trans (hP _)
  set d : ℕ := 2 * m - 4
  set B : ℝ := 1 + (d.factorial : ℝ) / π ^ d with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨Real.sqrt (P * B / 4), Real.sqrt_nonneg _, fun τ ↦ ?_⟩
  have hv := τ.im_pos
  set v := τ.im with hvdef
  set s := v ^ ((2 * m : ℝ) - 1 / 2) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hv.le _
  have hp := hP τ
  unfold nYK at hp
  set Nm := ‖compY r Y.Y0 Y.Y1 τ‖ with hNm
  have h2 : Nm ^ 2 * s ≤ P := by
    have h0 : 0 ≤ ‖Y.Y0 τ‖ ^ 2 * s := by positivity
    have h1 : 0 ≤ ‖Y.Y1 τ‖ ^ 2 * s := by positivity
    rw [hNm]; unfold compY; split_ifs <;> nlinarith
  set E := Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * v / 2)) with hEdef
  set e := Real.exp (-(π * v)) with hedef
  have hnorm : ‖uFNK Y n r τ‖ = s / 2 * E * Nm := by
    unfold uFNK
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wvK_nonneg m _), wvK_eq m hv,
      Complex.norm_conj, norm_eN, UpperHalfPlane.coe_im, hs, hEdef, hNm, hvdef]
    ring
  have hsplit : s = v ^ 4 * v ^ ((2 * m : ℝ) - 9 / 2) := by
    rw [hs, show (2 * (m : ℝ)) - 1 / 2 = ((4 : ℕ) : ℝ) + ((2 * m : ℝ) - 9 / 2) by push_cast; ring,
      Real.rpow_add hv, Real.rpow_natCast]
  have hN' : (3 : ℝ) ≤ ((4 * n - r ^ 2 : ℤ) : ℝ) := by exact_mod_cast hN
  have hE2 : E ^ 2 ≤ e * e ^ 2 := by
    have h1 : E ^ 2 = Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * v)) := by
      rw [hEdef, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have h2' : e * e ^ 2 = Real.exp (-(3 * π * v)) := by
      rw [hedef, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [h1, h2', Real.exp_le_exp]
    have hpv : 0 < π * v := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hN' hpv.le]
  have hd : v ^ d * e ≤ (d.factorial : ℝ) / π ^ d := pow_mul_exp_neg_le d Real.pi_pos hv.le
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hcore : (1 + v ^ d) * e ≤ B := by rw [add_mul, one_mul]; linarith
  have hr := rpow_two_mul_sub_nine_half_le hm hv
  have hsE : s * E ^ 2 ≤ v ^ 4 * B * e ^ 2 := by
    rw [hsplit]
    calc v ^ 4 * v ^ ((2 * m : ℝ) - 9 / 2) * E ^ 2
        ≤ v ^ 4 * (1 + v ^ d) * (e * e ^ 2) := by gcongr
      _ = v ^ 4 * ((1 + v ^ d) * e) * e ^ 2 := by ring
      _ ≤ v ^ 4 * B * e ^ 2 := by gcongr
  have hsq : ‖uFNK Y n r τ‖ ^ 2 ≤ (Real.sqrt (P * B / 4) * (v ^ 2 * e)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hnorm]
    have hsE0 : 0 ≤ s * E ^ 2 := by positivity
    calc (s / 2 * E * Nm) ^ 2 = (Nm ^ 2 * s) * (s * E ^ 2) / 4 := by ring
      _ ≤ P * (v ^ 4 * B * e ^ 2) / 4 := by gcongr
      _ = P * B / 4 * (v ^ 2 * e) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

theorem lintegral_strip_uFNK_ne_top {m : ℕ} (hm : 5 ≤ m) {Y : PlusPairK m} {n r : ℤ}
    (hN : 3 ≤ 4 * n - r ^ 2) : ∫⁻ τ in strip, ‖uFNK Y n r τ‖ₑ ≠ ⊤ := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_uFNK_le hm (Y := Y) hN
  refine ne_top_of_le_ne_top (lintegral_strip_majorant_ne_top hK0 Real.pi_pos)
    (lintegral_mono fun τ ↦ ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hK τ)

theorem integrableOn_uFNK {m : ℕ} (hm : 5 ≤ m) {Y : PlusPairK m} {n r : ℤ}
    (hN : 3 ≤ 4 * n - r ^ 2) (hc : Continuous fun τ : ℍ ↦ compY r Y.Y0 Y.Y1 τ) :
    IntegrableOn (uFNK Y n r) strip :=
  ⟨(continuous_uFNK hc).measurable.aestronglyMeasurable,
    lt_top_iff_ne_top.mpr (lintegral_strip_uFNK_ne_top hm hN)⟩

theorem integral_strip_uFNK_eq_fdo {m : ℕ} (hm : 5 ≤ m) {Y : PlusPairK m} {n r : ℤ}
    (hN : 3 ≤ 4 * n - r ^ 2) (hc : Continuous fun τ : ℍ ↦ compY r Y.Y0 Y.Y1 τ) :
    ∫ τ in strip, uFNK Y n r τ = ∫ τ in ModularGroup.fdo, uWNK hm Y n r hN τ / 2 := by
  rw [integral_strip_eq_fdo_tsum (continuous_uFNK hc).measurable (uFNK_vadd Y n r)
    (lintegral_strip_uFNK_ne_top hm hN)]
  exact setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun z _ ↦
    tsum_uFNK hm Y n r hN z

theorem uFNK_pt {m : ℕ} (Y : PlusPairK m) (n r : ℤ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    uFNK Y n r (pt x hy) =
      ((wvK m y * Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * y / 2)) : ℝ) : ℂ) *
        conj (compY r Y.Y0 Y.Y1 (x + y * I) *
          cexp (-(2 * π * I * (((4 * n - r ^ 2 : ℤ) : ℂ) * x / 4)))) := by
  unfold uFNK eN
  rw [im_pt, coe_pt]
  set N : ℤ := 4 * n - r ^ 2
  have e1 : 2 * π * I * ((N : ℂ) * ((x : ℂ) + y * I) / 4) =
      2 * π * I * ((N : ℂ) * x / 4) + ((-(π * (N : ℝ) * y / 2)) : ℝ) := by
    push_cast
    linear_combination (π * (N : ℂ) * y / 2) * I_sq
  have e2 : conj (cexp (-(2 * π * I * ((N : ℂ) * x / 4)))) =
      cexp (2 * π * I * ((N : ℂ) * x / 4)) := by
    rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal, map_ofNat]
  rw [e1, Complex.exp_add, map_mul, e2, ← Complex.ofReal_exp]
  push_cast
  ring

theorem integral_Ico_uFNK {m : ℕ} {Y : PlusPairK m} {n r : ℤ} (b : ℂ)
    (hF : ∀ y : ℝ, 0 < y → ∫ x in (0 : ℝ)..1, compY r Y.Y0 Y.Y1 (x + y * I) *
      cexp (-(2 * π * I * (((4 * n - r ^ 2 : ℤ) : ℂ) * x / 4))) =
      b * Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * y / 2))) {y : ℝ} (hy : 0 < y) :
    ∫ x in Ico (0 : ℝ) 1, uFNK Y n r (pt x hy) =
      ((wvK m y * Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * y)) : ℝ) : ℂ) * conj b := by
  rw [setIntegral_congr_fun measurableSet_Ico (fun x _ ↦ uFNK_pt Y n r x hy), integral_const_mul,
    integral_conj, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    hF y hy, map_mul, Complex.conj_ofReal]
  have e : Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * y)) =
      Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * y / 2)) *
        Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * y / 2)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]; push_cast; ring

/-- The weight-`2m` Poincaré pairing constant `κ_N^{(2m)} = Γ(2m − 3/2) / (πN)^{2m − 3/2}`
(at `m = 5`: `17/2`; at `m = 6`: `21/2`). -/
noncomputable def kappaNK (m : ℕ) (N : ℝ) : ℝ :=
  Real.Gamma ((2 * m : ℝ) - 3 / 2) / (π * N) ^ ((2 * m : ℝ) - 3 / 2)

theorem kappaNK_pos {m : ℕ} (hm : 1 ≤ m) {N : ℝ} (hN : 0 < N) : 0 < kappaNK m N := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos (by positivity) _)

theorem kappaNK_eq_rpow_mul {m : ℕ} {N : ℝ} (hN : 0 < N) :
    kappaNK m N = (1 / (π * N)) ^ ((2 * m : ℝ) - 3 / 2) * Real.Gamma ((2 * m : ℝ) - 3 / 2) := by
  unfold kappaNK
  rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow]
  ring

theorem kappaNK_five {N : ℝ} (hN : 0 < N) : kappaNK 5 N = kappaN N := by
  rw [kappaNK_eq_rpow_mul hN, kappaN]
  norm_num

/-- **The strip integral at weight `2m`**: `∫_{strip} F dμ = b̄ κ_N^{(2m)} / 2`. -/
theorem integral_strip_uFNK {m : ℕ} (hm : 5 ≤ m) {Y : PlusPairK m} {n r : ℤ}
    (hN : 3 ≤ 4 * n - r ^ 2) (hc : Continuous fun τ : ℍ ↦ compY r Y.Y0 Y.Y1 τ) (b : ℂ)
    (hF : ∀ y : ℝ, 0 < y → ∫ x in (0 : ℝ)..1, compY r Y.Y0 Y.Y1 (x + y * I) *
      cexp (-(2 * π * I * (((4 * n - r ^ 2 : ℤ) : ℂ) * x / 4))) =
      b * Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * y / 2))) :
    ∫ τ in strip, uFNK Y n r τ =
      conj b * ((kappaNK m ((4 * n - r ^ 2 : ℤ) : ℝ) / 2 : ℝ) : ℂ) := by
  rw [integral_strip_iterated _ (integrableOn_uFNK hm hN hc)]
  have hmR : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hin : ∀ y ∈ Ioi (0 : ℝ), ∫ x in Ico (0 : ℝ) 1,
      TauTrack.Haberland.planeIntegrand (uFNK Y n r) (x, y) =
      ((y ^ (((2 * m : ℝ) - 3 / 2) - 1) *
        Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * y)) / 2 : ℝ) : ℂ) * conj b := by
    intro y hy
    have hy' : (0 : ℝ) < y := hy
    rw [setIntegral_congr_fun measurableSet_Ico (fun x _ ↦ planeIntegrand_pt _ x hy'),
      integral_const_mul, integral_Ico_uFNK b hF hy', ← mul_assoc]
    congr 1
    rw [wvK_eq m hy', ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    have hs : y ^ ((2 * m : ℝ) - 1 / 2) = y ^ 2 * y ^ (((2 * m : ℝ) - 3 / 2) - 1) := by
      rw [show (2 * (m : ℝ)) - 1 / 2 = ((2 : ℕ) : ℝ) + (((2 * m : ℝ) - 3 / 2) - 1) by
        push_cast; ring, Real.rpow_add hy', Real.rpow_natCast]
    rw [hs]
    field_simp
  have hNpos : (0 : ℝ) < ((4 * n - r ^ 2 : ℤ) : ℝ) := by
    have : (3 : ℝ) ≤ ((4 * n - r ^ 2 : ℤ) : ℝ) := by exact_mod_cast hN
    linarith
  have hpos : 0 < π * ((4 * n - r ^ 2 : ℤ) : ℝ) := by positivity
  rw [setIntegral_congr_fun measurableSet_Ioi hin, integral_mul_const, integral_complex_ofReal,
    integral_div, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hpos,
    ← kappaNK_eq_rpow_mul hNpos]
  ring

/-- **The unfolded pairing at weight `2m`**:
`∫_{𝒟ᵒ} (v^{2m − ½} / 2)(P₀ Ȳ₀ + P₁ Ȳ₁) dμ = b̄ · κ_N^{(2m)}`. -/
theorem integral_fdo_uWNK {m : ℕ} (hm : 5 ≤ m) {Y : PlusPairK m} {n r : ℤ}
    (hN : 3 ≤ 4 * n - r ^ 2) (hc : Continuous fun τ : ℍ ↦ compY r Y.Y0 Y.Y1 τ) (b : ℂ)
    (hF : ∀ y : ℝ, 0 < y → ∫ x in (0 : ℝ)..1, compY r Y.Y0 Y.Y1 (x + y * I) *
      cexp (-(2 * π * I * (((4 * n - r ^ 2 : ℤ) : ℂ) * x / 4))) =
      b * Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * y / 2))) :
    ∫ τ in ModularGroup.fdo, uWNK hm Y n r hN τ =
      conj b * (kappaNK m ((4 * n - r ^ 2 : ℤ) : ℝ) : ℂ) := by
  have h := integral_strip_uFNK_eq_fdo hm hN hc
  rw [integral_strip_uFNK hm hN hc b hF, integral_div] at h
  rw [eq_div_iff two_ne_zero] at h
  rw [← h]
  push_cast
  ring

/-- Expanded-integrand form of `integral_fdo_uWNK`. -/
theorem integral_fdo_pjPlusK_pair {m : ℕ} (hm : 5 ≤ m) {Y : PlusPairK m} {n r : ℤ}
    (hN : 3 ≤ 4 * n - r ^ 2) (hc : Continuous fun τ : ℍ ↦ compY r Y.Y0 Y.Y1 τ) (b : ℂ)
    (hF : ∀ y : ℝ, 0 < y → ∫ x in (0 : ℝ)..1, compY r Y.Y0 Y.Y1 (x + y * I) *
      cexp (-(2 * π * I * (((4 * n - r ^ 2 : ℤ) : ℂ) * x / 4))) =
      b * Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * y / 2))) :
    ∫ τ in ModularGroup.fdo,
        ((pjPlusK m hm n r hN).hMu0 τ * conj (Y.Y0 τ) +
          (pjPlusK m hm n r hN).hMu1 τ * conj (Y.Y1 τ)) *
          (((τ.im ^ ((2 * m : ℝ) - 1 / 2) / 2 : ℝ) : ℂ)) =
      conj b * (kappaNK m ((4 * n - r ^ 2 : ℤ) : ℝ) : ℂ) := by
  have h := integral_fdo_uWNK hm hN hc b hF
  simpa only [uWNK_eq_mul_rpow] using h

end UnfoldK

/-! ## Plus-space Petersson inner product, norm, and one-dimensional specialization -/

section PlusK

/-- **The `e(Nτ/4)`-coefficient of `H_μ`** for any weight `k : ℤ` and `H : PlusCuspForm k`. -/
theorem integral_compY_fourierK {k : ℤ} (H : PlusCuspForm k) (n r : ℤ) {y : ℝ} (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1, compY r H.hMu0 H.hMu1 (x + y * I) *
      cexp (-(2 * π * I * (((4 * n - r ^ 2 : ℤ) : ℂ) * x / 4))) =
      H.coeff (4 * n - r ^ 2) * Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * y / 2)) := by
  have hmod := emod_four_disc n r
  have key : ∀ ρ : ℤ, (4 * n - r ^ 2) % 4 = ρ →
      ∫ x in (0 : ℝ)..1, qser (resPart H.coeff ρ) (((x : ℂ) + y * I) / 4) *
        cexp (-(2 * π * I * (((4 * n - r ^ 2 : ℤ) : ℂ) * x / 4))) =
      H.coeff (4 * n - r ^ 2) * Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * y / 2)) := by
    intro ρ hρ
    have h := integral_qser_fourier (qsummable_resPart H.qsummable ρ)
      (resPart_nonpos H.coeff_nonpos ρ) (N := 4 * n - r ^ 2)
      (fun M hM ↦ by have := resPart_ne_zero hM; omega) hy
    rw [h]
    congr 1
    unfold resPart
    simp only [hρ, ↓reduceIte]
  rcases Int.even_or_odd r with he | ho
  · have hc : ∀ τ, compY r H.hMu0 H.hMu1 τ = qser (resPart H.coeff 0) (τ / 4) := fun τ ↦ by
      simp only [compY, he, ↓reduceIte]; rfl
    simp only [hc]
    exact key 0 (by rw [hmod]; simp [he])
  · have hne : ¬Even r := Int.not_even_iff_odd.mpr ho
    have hc : ∀ τ, compY r H.hMu0 H.hMu1 τ = qser (resPart H.coeff 3) (τ / 4) := fun τ ↦ by
      simp only [compY, hne, ↓reduceIte]; rfl
    simp only [hc]
    exact key 3 (by rw [hmod]; simp [hne])

theorem continuous_compY_plusK {k : ℤ} (r : ℤ) (H : PlusCuspForm k) :
    Continuous fun τ : ℍ ↦ compY r H.hMu0 H.hMu1 τ := by
  unfold compY
  split_ifs
  · exact continuous_hMu0 H
  · exact continuous_hMu1 H

/-- Kohnen–Zagier's Petersson inner product on `S⁺_{2m − ½}(Γ₀(4))`:
`⟨G, H⟩ = 4^{−(2m − ½)} ∫_{𝒟ᵒ} (G₀ H̄₀ + G₁ H̄₁) v^{2m − ½} dμ`. -/
noncomputable def plusInnerK {m : ℕ} (G H : PlusCuspForm ((2 * m : ℕ) : ℤ)) : ℂ :=
  (((4 : ℝ) ^ (-((2 * m : ℝ) - 1 / 2)) : ℝ) : ℂ) * ∫ τ in ModularGroup.fdo,
    (G.hMu0 τ * conj (H.hMu0 τ) + G.hMu1 τ * conj (H.hMu1 τ)) *
      ((τ.im ^ ((2 * m : ℝ) - 1 / 2) : ℝ) : ℂ)

/-- Kohnen–Zagier's Petersson norm `⟨H, H⟩` on `S⁺_{2m − ½}(Γ₀(4))` (`PeterssonNorms.plusPet`). -/
noncomputable abbrev plusPetK {m : ℕ} (H : PlusCuspForm ((2 * m : ℕ) : ℤ)) : ℝ := plusPet H

theorem plusPetK_pos {m : ℕ} {H : PlusCuspForm ((2 * m : ℕ) : ℤ)} (hH : H.coeff ≠ 0) :
    0 < plusPetK H :=
  plusPet_pos H ⟨m, by omega⟩ hH

theorem plusInnerK_self {m : ℕ} (G : PlusCuspForm ((2 * m : ℕ) : ℤ)) :
    plusInnerK G G = (plusPetK G : ℂ) := by
  unfold plusInnerK plusPetK plusPet
  have hexp : (((2 * m : ℕ) : ℤ) : ℝ) - 1 / 2 = (2 * m : ℝ) - 1 / 2 := by push_cast; ring
  rw [hexp, Complex.ofReal_mul, ← integral_complex_ofReal]
  congr 1
  refine setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun τ _ ↦ ?_
  unfold petNorm
  rw [hexp, Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq]
  push_cast
  ring

/-- **Reproducing property at weight `2m`**:
`⟨P_{(n,r)}^{(2m)}, H⟩ = 2 · 4^{−(2m − ½)} κ_N^{(2m)} c̄_H(N)`. -/
theorem plusInnerK_pjPlusK {m : ℕ} (hm : 5 ≤ m) (n r : ℤ) (hN : 3 ≤ 4 * n - r ^ 2)
    (H : PlusCuspForm ((2 * m : ℕ) : ℤ)) :
    plusInnerK (pjPlusK m hm n r hN) H =
      ((2 * (4 : ℝ) ^ (-((2 * m : ℝ) - 1 / 2)) *
        kappaNK m ((4 * n - r ^ 2 : ℤ) : ℝ) : ℝ) : ℂ) *
        conj (H.coeff (4 * n - r ^ 2)) := by
  have h := integral_fdo_uWNK hm (Y := PlusPairK.ofPlus H) hN (continuous_compY_plusK r H)
    (H.coeff (4 * n - r ^ 2)) (fun _ hy ↦ integral_compY_fourierK H n r hy)
  have hu : ∀ τ : ℍ, uWNK hm (PlusPairK.ofPlus H) n r hN τ =
      ((pjPlusK m hm n r hN).hMu0 τ * conj (H.hMu0 τ) +
        (pjPlusK m hm n r hN).hMu1 τ * conj (H.hMu1 τ)) *
        ((τ.im ^ ((2 * m : ℝ) - 1 / 2) : ℝ) : ℂ) / 2 := fun τ ↦ by
    rw [uWNK_eq_mul_rpow]
    dsimp only [PlusPairK.ofPlus]
    push_cast
    ring
  simp only [hu] at h
  rw [integral_div, div_eq_iff two_ne_zero] at h
  unfold plusInnerK
  rw [h]
  push_cast
  ring

/-- On a one-dimensional space `dim J^cusp_{2m, 1} = 1`, every plus cusp form is a scalar multiple
of a nonzero generator `H`, componentwise. -/
theorem exists_hMu_eq_smul_of_finrank_eq_one {m : ℕ} (hm : 2 ≤ m)
    (h1 : Module.finrank ℂ (jacobiCuspCoeffs ((2 * m : ℕ) : ℤ)) = 1)
    {H : PlusCuspForm ((2 * m : ℕ) : ℤ)} (hH : H.coeff ≠ 0)
    (G : PlusCuspForm ((2 * m : ℕ) : ℤ)) :
    ∃ β : ℂ, G.coeff = β • H.coeff ∧
      ∀ τ : ℂ, G.hMu0 τ = β * H.hMu0 τ ∧ G.hMu1 τ = β * H.hMu1 τ := by
  have hkm : ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) := by push_cast; ring
  set v : jacobiCuspCoeffs ((2 * m : ℕ) : ℤ) :=
    ⟨H.coeff, (mem_jacobiCuspCoeffs_iff_plus hkm hm _).mpr ⟨H, rfl⟩⟩
  have hv : v ≠ 0 := fun h ↦ hH (congrArg Subtype.val h)
  obtain ⟨β, hβ⟩ := (finrank_eq_one_iff_of_ne_zero' v hv).mp h1
    ⟨G.coeff, (mem_jacobiCuspCoeffs_iff_plus hkm hm _).mpr ⟨G, rfl⟩⟩
  have hG : G.coeff = β • H.coeff := (congrArg Subtype.val hβ).symm
  refine ⟨β, hG, fun τ ↦ ⟨?_, ?_⟩⟩
  · show qser (resPart G.coeff 0) (τ / 4) = β * qser (resPart H.coeff 0) (τ / 4)
    rw [← qser_smul]; congr 1; funext N; rw [hG, resPart_smul]
  · show qser (resPart G.coeff 3) (τ / 4) = β * qser (resPart H.coeff 3) (τ / 4)
    rw [← qser_smul]; congr 1; funext N; rw [hG, resPart_smul]

/-- **One-dimensional Poincaré proportionality at any weight `2m` (`m ≥ 5`)**: when
`dim J^cusp_{2m, 1} = 1` with nonzero generator `H`, `P_{(n,r)}^{(2m)} = β H` with
`β ⟨H, H⟩ = 2 · 4^{−(2m − ½)} κ_N^{(2m)} c̄_H(N)`. -/
theorem pjPlusK_eq_smul_of_finrank_eq_one {m : ℕ} (hm : 5 ≤ m)
    (h1 : Module.finrank ℂ (jacobiCuspCoeffs ((2 * m : ℕ) : ℤ)) = 1)
    {H : PlusCuspForm ((2 * m : ℕ) : ℤ)} (hH : H.coeff ≠ 0)
    (n r : ℤ) (hN : 3 ≤ 4 * n - r ^ 2) :
    ∃ β : ℂ,
      (∀ τ : ℂ, (pjPlusK m hm n r hN).hMu0 τ = β * H.hMu0 τ ∧
        (pjPlusK m hm n r hN).hMu1 τ = β * H.hMu1 τ) ∧
      β * (plusPetK H : ℂ) =
        ((2 * (4 : ℝ) ^ (-((2 * m : ℝ) - 1 / 2)) *
          kappaNK m ((4 * n - r ^ 2 : ℤ) : ℝ) : ℝ) : ℂ) *
          conj (H.coeff (4 * n - r ^ 2)) := by
  obtain ⟨β, -, hβ⟩ := exists_hMu_eq_smul_of_finrank_eq_one (by omega) h1 hH (pjPlusK m hm n r hN)
  refine ⟨β, hβ, ?_⟩
  have hI : ∫ τ in ModularGroup.fdo, ((pjPlusK m hm n r hN).hMu0 τ * conj (H.hMu0 τ) +
      (pjPlusK m hm n r hN).hMu1 τ * conj (H.hMu1 τ)) *
      ((τ.im ^ ((2 * m : ℝ) - 1 / 2) : ℝ) : ℂ) =
      β * ∫ τ in ModularGroup.fdo, (H.hMu0 τ * conj (H.hMu0 τ) +
        H.hMu1 τ * conj (H.hMu1 τ)) * ((τ.im ^ ((2 * m : ℝ) - 1 / 2) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun τ _ ↦ ?_
    rw [(hβ τ).1, (hβ τ).2]
    ring
  have h2 : plusInnerK (pjPlusK m hm n r hN) H = β * plusInnerK H H := by
    unfold plusInnerK
    rw [hI]
    ring
  rw [← plusInnerK_self, ← h2, plusInnerK_pjPlusK]

theorem hTwelve_coeff_ne_zero : hTwelve.coeff ≠ 0 := fun h ↦ by
  have := hTwelve_coeff_four
  rw [h] at this
  norm_num at this

/-- `⟨h₁₂, h₁₂⟩ > 0` for the plus form of `φ_{12,1}`. -/
theorem plusPetK_hTwelve_pos : 0 < plusPetK (m := 6) hTwelve :=
  plusPetK_pos hTwelve_coeff_ne_zero

/-- **Specialization to `m = 6` (`φ_{12,1}`, weight `23/2`)**:
`P_{(n,r)}^{(12)} = β h₁₂` with `β ⟨h₁₂, h₁₂⟩ = 2 · 4^{−23/2} κ_N^{(12)} c̄_{h₁₂}(N)`. -/
theorem pjPlusK_twelve_eq_smul (n r : ℤ) (hN : 3 ≤ 4 * n - r ^ 2) :
    ∃ β : ℂ,
      (∀ τ : ℂ, (pjPlusK 6 (by norm_num) n r hN).hMu0 τ = β * hTwelve.hMu0 τ ∧
        (pjPlusK 6 (by norm_num) n r hN).hMu1 τ = β * hTwelve.hMu1 τ) ∧
      β * (plusPetK (m := 6) hTwelve : ℂ) =
        ((2 * (4 : ℝ) ^ (-((2 * (6 : ℕ) : ℝ) - 1 / 2)) *
          kappaNK 6 ((4 * n - r ^ 2 : ℤ) : ℝ) : ℝ) : ℂ) *
          conj (hTwelve.coeff (4 * n - r ^ 2)) :=
  pjPlusK_eq_smul_of_finrank_eq_one (m := 6) (by norm_num) finrank_jacobiCuspCoeffs_twelve
    hTwelve_coeff_ne_zero n r hN

end PlusK

end TauTrack.ShimuraKohnen
