import TauTrack.Linkups.Selmer11a2
import TauTrack.Linkups.BSD11a3

/-!
# The Birch–Swinnerton-Dyer conjecture for Cremona's 11a2

**Labels.** Cremona's labels throughout: `E₁ = 11a1 = X₀(11)` (TauCeti's `curve11a2`),
`E₂ = 11a2` (TauCeti's `curve11a1`, LMFDB 11.a1), `E₃ = 11a3 = X₁(11)` (TauCeti's `curve11a3`).

Vélu's `φ : E₁ → E₂` (`Velu11a2.phi11a2`) has kernel `E₁(ℚ) = ⟨(5, 5)⟩` and `φ^*ω₂ = ω₁`.

**The real place.** `E₂(ℝ)` is connected: the 2-division polynomial `4t³ − 4t² − 31280t − 1054319`
has one real root `e = 102.44656024890…`, and `e > 102446560248907/10¹²`, which makes the quadratic
cofactor `(2x + e − 1)² + 3e² − 2e − 31281` positive. (The two complex roots are
`−50.72328… ± 1.8·10⁻⁵ i`: the discriminant `−11` is tiny against the coefficients, so the bound
needs twelve decimals.) TauCeti's `mem_range_pointMapHom_of_le_xCoord` then puts every real point
of `E₂` in the image of `φ` (`range_pointMapHom_phi11a2Real_eq_top`). The real kernel of `φ` has
the 5 points of `E₁(ℚ)` and at most `deg φ = 5` (`natCard_ker_phi11a2Real`). So the real Kummer
ratio of `φ` is `1/5` and **`Ω(E₂) = Ω(E₁)/5`** (`minimalRealPeriod_cremona11a2`, TauCeti's
`abs_mul_minimalRealPeriod_mul_realKummerRatio_of_isGlobalMinimal`).

**The BSD quotient.** With `Ш(E₂) = 0` (`Selmer11a2.sha_cremona11a2_eq_bot`), `E₂(ℚ) = 0`, regulator
`1` and Tamagawa product `1` (`Curve11a2`),
`Ω(E₂)·Reg·#Ш·∏c_p/#E₂(ℚ)²_tors = Ω(E₁)/5`, which is the BSD quotient of `E₁`
(`bsdQuotient_cremona11a2`). TauCeti's `birchSwinnertonDyer_iff_of_bsdQuotient_eq` carries the
Birch–Swinnerton-Dyer formula of `E₁` (`Index11.birchSwinnertonDyer_curve11a2`) to `E₂`
(`birchSwinnertonDyer_cremona11a2`); `L(E₂, s) = L(E₁, s)` is entire, so the strong form of
`formal-conjectures` holds (`strongBSD_cremona11a2`). `strongBSD_isogenyClass_X₀_11` collects the
three curves of the isogeny class of `X₀(11)`.

## Classical links

* Vélu's formulas (Vélu 1971) for `φ`; Cassels' local formula for the Kummer ratios of an isogeny
  (Cassels 1965) at `ℝ` and at `5`; Tate's isogeny invariance of the BSD quotient (Tate 1966,
  Cassels 1965) — here proved for this pair from the explicit local data, with `#Ш(E₂) = 1` from
  the `ψ`-descent of `Selmer11a2`.
-/

open WeierstrassCurve TauCeti TauCeti.Isogeny
open TauCeti.WorkedExamples (curve11a1 curve11a2 curve11a3)

namespace TauTrack.Linkups.BSD11a2

open TauTrack.S52 TauTrack.Linkups.Velu11a2 TauTrack.Linkups.Curve11a2
open TauTrack.Linkups.BSD11a3 (mapAlong_injective)

/-! ## The real place: `φ` is onto on real points, with kernel of order 5 -/

section Real

/-- Vélu's isogeny `φ : 11a1 → 11a2` over `ℝ`. -/
noncomputable abbrev phi11a2Real := phi11a2.map (algebraMap ℚ ℝ)

/-- `Ψ₂Sq(11a2) = 4x³ − 4x² − 31280x − 1054319` over `ℝ`. -/
theorem eval_Ψ₂Sq_W2Real (t : ℝ) :
    (W2.map (algebraMap ℚ ℝ)).Ψ₂Sq.eval t = 4 * t ^ 3 - 4 * t ^ 2 - 31280 * t - 1054319 := by
  simp [WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

/-- **`φ` is onto on real points**: `11a2(ℝ)` lies over `[e, ∞)`, `e` the one real root of
`4x³ − 4x² − 31280x − 1054319`, and TauCeti's `mem_range_pointMapHom_of_le_xCoord` covers it. -/
theorem range_pointMapHom_phi11a2Real_eq_top :
    (Hom.ofIsogeny phi11a2Real).pointMapHom.range = ⊤ := by
  classical
  obtain ⟨e, he, hpos⟩ :=
    WeierstrassCurve.Affine.exists_isRoot_Ψ₂Sq_and_forall_lt_pos_eval (W2.map (algebraMap ℚ ℝ))
  have he0 : 4 * e ^ 3 - 4 * e ^ 2 - 31280 * e - 1054319 = 0 := by
    rw [← eval_Ψ₂Sq_W2Real]
    exact he
  have heq : (102446560248907 : ℝ) / 1000000000000 ≤ e := by
    by_contra h
    have := hpos (not_le.mp h)
    rw [eval_Ψ₂Sq_W2Real] at this
    norm_num at this
  have hc : (0 : ℝ) < 3 * e ^ 2 - 2 * e - 31281 := by
    have hq : (0 : ℝ) < 3 * ((102446560248907 : ℝ) / 1000000000000) ^ 2 -
        2 * ((102446560248907 : ℝ) / 1000000000000) - 31281 := by norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr heq)
      (by linarith : (0 : ℝ) ≤ 3 * e + 3 * ((102446560248907 : ℝ) / 1000000000000) - 2)]
  rw [eq_top_iff]
  rintro R -
  rcases eq_or_ne R 0 with rfl | hR
  · exact zero_mem _
  obtain ⟨x, y, h, rfl⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hR
  refine mem_range_pointMapHom_of_le_xCoord phi11a2Real hpos ?_
  rw [WeierstrassCurve.Affine.Point.xCoord_some]
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hnn := (WeierstrassCurve.Affine.exists_equation_iff_nonneg_eval_Ψ₂Sq
    (W := W2.map (algebraMap ℚ ℝ))).mp ⟨y, h.1⟩
  rw [eval_Ψ₂Sq_W2Real] at hnn
  have hQ : 0 < (2 * x + e - 1) ^ 2 + 3 * e ^ 2 - 2 * e - 31281 := by
    nlinarith [sq_nonneg (2 * x + e - 1)]
  nlinarith [mul_pos (sub_pos.mpr hlt) hQ]

/-- **The real kernel of `φ` has 5 points**: it contains the 5 rational points of `11a1`, and over
`ℂ` the kernel has `deg φ = 5` points. -/
theorem natCard_ker_phi11a2Real : Nat.card (Hom.ofIsogeny phi11a2Real).pointMapHom.ker = 5 := by
  classical
  have hfin : Finite (Hom.ofIsogeny phi11a2Real).pointMapHom.ker :=
    (Hom.ofIsogeny phi11a2Real).finite_ker_pointMapHom (Hom.ofIsogeny_ne_zero _)
  apply le_antisymm
  · -- the real kernel injects into the complex kernel, of order `deg φ = 5`
    let fC := algebraMap ℝ ℂ
    let φC := phi11a2Real.map fC
    have hdeg : φC.degree = 5 := by
      simp only [φC, phi11a2Real, Isogeny.degree_map, degree_phi11a2]
    let ι : (Hom.ofIsogeny phi11a2Real).pointMapHom.ker → φC.toPointHom.ker := fun R ↦
      ⟨Affine.Point.mapAlong fC fC.injective R.1, by
        rw [AddMonoidHom.mem_ker, ← Hom.pointMap_ofIsogeny_eq_toPointHom, ← Hom.ofIsogeny_map,
          Hom.pointMap_map, (Hom.mem_ker_pointMapHom_iff _ _).mp R.2,
          Affine.Point.mapAlong_zero]⟩
    have hι : Function.Injective ι := fun R S hRS ↦
      Subtype.ext (mapAlong_injective fC fC.injective (congrArg Subtype.val hRS))
    calc Nat.card (Hom.ofIsogeny phi11a2Real).pointMapHom.ker ≤ Nat.card φC.toPointHom.ker :=
          Nat.card_le_card_of_injective ι hι
      _ = 5 := by rw [Isogeny.card_ker_toPointHom_eq_degree, hdeg]
  · -- the five rational points of `11a1` lie in the real kernel
    let fR := algebraMap ℚ ℝ
    let ι : W1.Point → (Hom.ofIsogeny phi11a2Real).pointMapHom.ker := fun R ↦
      ⟨Affine.Point.mapAlong fR fR.injective R, by
        rw [Hom.mem_ker_pointMapHom_iff, ← Hom.ofIsogeny_map, Hom.pointMap_map,
          pointMap_phi11a2_eq_zero, Affine.Point.mapAlong_zero]⟩
    have hι : Function.Injective ι := fun R S hRS ↦
      mapAlong_injective fR fR.injective (congrArg Subtype.val hRS)
    calc 5 = Nat.card W1.Point := card_point_curve11a2.symm
      _ ≤ _ := Nat.card_le_card_of_injective ι hι

/-- **The real Kummer ratio of `φ` is `1/5`.** -/
theorem realKummerRatio_phi11a2 : phi11a2.realKummerRatio = 1 / 5 := by
  classical
  rw [realKummerRatio_def, kummerRatio_def]
  change ((Hom.ofIsogeny phi11a2Real).pointMapHom.range.index : ℚ) /
    Nat.card (Hom.ofIsogeny phi11a2Real).pointMapHom.ker = 1 / 5
  rw [range_pointMapHom_phi11a2Real_eq_top, AddSubgroup.index_top, natCard_ker_phi11a2Real]
  norm_num

/-- **`Ω(11a2) = Ω(11a1)/5`**: the real place of Cassels' formula, with `φ^*ω₂ = ω₁` and real
Kummer ratio `1/5`. -/
theorem minimalRealPeriod_cremona11a2 :
    (curve11a1.baseChange ℚ).minimalRealPeriod =
      (curve11a2.baseChange ℚ).minimalRealPeriod / 5 := by
  have h := abs_mul_minimalRealPeriod_mul_realKummerRatio_of_isGlobalMinimal phi11a2
    pullbackDifferential_phi11a2_eq_one_smul TauTrack.Szpiro.isGlobalMinimal_E11Q
    isGlobalMinimal_cremona11a2
  rw [realKummerRatio_phi11a2] at h
  push_cast at h
  linarith

end Real

/-! ## The Birch–Swinnerton-Dyer formula -/

section BSD

open TauTrack.Linkups.Selmer11a2

/-- **The BSD quotients of 11a2 and 11a1 agree**: `Ω(11a2)·1·1·1/1² = Ω(11a1)/5`. -/
theorem bsdQuotient_cremona11a2 :
    (curve11a1.baseChange ℚ).bsdQuotient = (curve11a2.baseChange ℚ).bsdQuotient := by
  have hreg : (curve11a1.baseChange ℚ).toAffine.regulator = 1 := by
    refine Affine.regulator_eq_one_of_finrank_eq_zero
      (W := (curve11a1.baseChange ℚ).toAffine) ?_
    have hle := Submodule.finrank_quotient_le
      (Submodule.torsion ℤ (curve11a1.baseChange ℚ).toAffine.Point)
    rw [finrank_point_cremona11a2] at hle
    exact Nat.le_zero.1 hle
  rw [bsdQuotient_def, hreg, tamagawaProduct_cremona11a2, card_torsion_cremona11a2,
    card_sha_cremona11a2, minimalRealPeriod_cremona11a2,
    TauTrack.Index11.bsdQuotient_curve11a2_eq_period_div_five]
  push_cast
  ring

/-- **The Birch–Swinnerton-Dyer conjecture for 11a2** (`y² + y = x³ − x² − 7820x − 263580`,
TauCeti's `curve11a1`), in TauCeti's form, with no hypotheses. -/
theorem birchSwinnertonDyer_cremona11a2 : (curve11a1.baseChange ℚ).BirchSwinnertonDyer :=
  (birchSwinnertonDyer_iff_of_bsdQuotient_eq phi11a2
    (by intros; exact bsdQuotient_cremona11a2.symm)).1
    TauTrack.Index11.birchSwinnertonDyer_curve11a2

/-- `L(11a2, s)` is entire: it is `L(11a1, s)`. -/
theorem exists_isContinuationOn_univ_cremona11a2 :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ (curve11a1.baseChange ℚ).LFunction) F Set.univ := by
  obtain ⟨F, hF⟩ :=
    TauTrack.BSDLadder.Level11BSDConsolidation.exists_isContinuationOn_univ_curve11a2
  exact ⟨F, by rwa [← phi11a2.LFunction_eq]⟩

/-- **Unconditional strong Birch–Swinnerton-Dyer conjecture for 11a2**
(`y² + y = x³ − x² − 7820x − 263580`, TauCeti's `curve11a1`), in the vocabulary of
`formal-conjectures`. -/
theorem strongBSD_cremona11a2 :
    TauTrack.BSDBridge.FormalConjectures.StrongBSD (curve11a1.baseChange ℚ).toAffine :=
  TauTrack.BSDBridge.strongBSD_of_birchSwinnertonDyer (curve11a1.baseChange ℚ)
    birchSwinnertonDyer_cremona11a2 exists_isContinuationOn_univ_cremona11a2

open TauTrack.BSDBridge.FormalConjectures in
/-- **Strong BSD for the isogeny class of `X₀(11)`**: Cremona's 11a1 (`X₀(11)`, TauCeti's
`curve11a2`), 11a2 (TauCeti's `curve11a1`) and 11a3 (`X₁(11)`, TauCeti's `curve11a3`), in the
vocabulary of `formal-conjectures`. -/
theorem strongBSD_isogenyClass_X₀_11 :
    StrongBSD (curve11a2.baseChange ℚ).toAffine ∧ StrongBSD (curve11a1.baseChange ℚ).toAffine ∧
      StrongBSD (curve11a3.baseChange ℚ).toAffine :=
  ⟨TauTrack.BSDBridge.strongBSD_curve11a1, strongBSD_cremona11a2,
    TauTrack.Linkups.BSD11a3.strongBSD_curve11a3⟩

/-- **The Birch–Swinnerton-Dyer formula for the isogeny class of `X₀(11)`**, in TauCeti's form:
Cremona's 11a1, 11a2 and 11a3. -/
theorem birchSwinnertonDyer_isogenyClass_X₀_11 :
    (curve11a2.baseChange ℚ).BirchSwinnertonDyer ∧ (curve11a1.baseChange ℚ).BirchSwinnertonDyer ∧
      (curve11a3.baseChange ℚ).BirchSwinnertonDyer :=
  ⟨TauTrack.Index11.birchSwinnertonDyer_curve11a2, birchSwinnertonDyer_cremona11a2,
    TauTrack.Linkups.BSD11a3.birchSwinnertonDyer_curve11a3⟩

end BSD

end TauTrack.Linkups.BSD11a2
