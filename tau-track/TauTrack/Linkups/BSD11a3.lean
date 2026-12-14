import TauTrack.Linkups.Isogeny11
import TauTrack.S48.Tamagawa11
import TauTrack.Szpiro.Tamagawa11
import TauTrack.Szpiro.ManinLattice11
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Isogeny.ProductFormula
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Fiber

/-!
# The Birch–Swinnerton-Dyer conjecture for `11a3`

`E₃ = 11a3 : y² + y = x³ − x²` is 5-isogenous to `E₁ = 11a1` by Vélu's `φ : E₃ → E₁`
(`BSDLadder.Velu11.phi11`). TauCeti reduces isogeny invariance of BSD to equality of the BSD
quotients (`Isogeny.birchSwinnertonDyer_iff_of_bsdQuotient_eq`), and BSD for `11a1` is in the corpus
(`Index11.birchSwinnertonDyer_curve11a2`). The quotients are

  `Ω(E₃) · R · #Ш(E₃) · c(E₃) / #E₃(ℚ)²_tors = Ω(E₃) · 1 · 1 · 1 / 25` and `Ω(E₁) / 5`,

so they agree once `Ω(E₃) = 5 Ω(E₁)`. That is the real place of Cassels' product formula:

* `c(E₃) = 1` (`tamagawaProduct_curve11a3`): good reduction away from 11, type `I₁` at 11;
* both equations are globally minimal, and `φ^*ω₁ = ω₃` (`Szpiro.Differential11`);
* `φ` is onto on real points (`range_pointMapHom_phi11Real_eq_top`): `E₁(ℝ)` is connected, the
  cubic `4x³ − 4x² − 40x − 79` having one real root, and TauCeti's
  `mem_range_pointMapHom_of_le_xCoord` puts every real point over the root in the image;
* the real kernel has 5 points (`natCard_ker_phi11Real`): the 5 rational points of `E₃` lie in it,
  and over `ℂ` the kernel of `φ` has exactly `deg φ = 5` points (TauCeti
  `card_ker_toPointHom_eq_degree`);
* so the real Kummer ratio `[E₁(ℝ) : φE₃(ℝ)] / #ker φ(ℝ)` is `1/5`, and TauCeti's
  `abs_mul_minimalRealPeriod_mul_realKummerRatio_of_isGlobalMinimal` gives `Ω(E₃) = 5 Ω(E₁)`
  (`minimalRealPeriod_curve11a3`).

Hence BSD for `11a3` in TauCeti's form (`birchSwinnertonDyer_curve11a3`) and the strong BSD
statement of `formal-conjectures` (`strongBSD_curve11a3`), with no hypotheses.
-/

open WeierstrassCurve IsDedekindDomain ValuativeRel TauCeti TauCeti.Isogeny
open TauCeti.WorkedExamples (curve11a2 curve11a3)
open scoped WithZero

namespace TauTrack.Linkups.BSD11a3

open TauTrack.S48 (primeEleven exists_integer_adicCompletion eq_primeEleven_of_mem
  irreducible_eleven_integer)

/-! ## The Tamagawa product of `11a3` -/

section Tamagawa

/-- The algebra structure `ℚ → ℚ_v` of the completion (as in `S48.Tamagawa11`). -/
noncomputable local instance (priority := 2000) algebraRatAdicCompletion
    (v : HeightOneSpectrum ℤ) : Algebra ℚ (v.adicCompletion ℚ) :=
  HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ v

/-- The residue rings of `ℤ` are finite. -/
local instance finiteQuotientInt (v : HeightOneSpectrum ℤ) : Finite (ℤ ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

/-- **`c_v(11a3) = 1` for `v ∤ 11`**: good reduction, `Δ = −11`. -/
theorem tamagawaNumberAt_curve11a3_of_notMem (v : HeightOneSpectrum ℤ)
    (hv : (11 : ℤ) ∉ v.asIdeal) : (curve11a3.baseChange ℚ).tamagawaNumberAt v = 1 := by
  have hI : IsIntegral 𝒪[v.adicCompletion ℚ]
      ((curve11a3.baseChange ℚ).baseChange (v.adicCompletion ℚ)) :=
    isIntegral_of_exists_lift _ (by simp)
      (by simpa using exists_integer_adicCompletion v (-1))
      (by simp) (by simp) (by simp)
  have hΔ' : v.valuation ℚ (curve11a3.baseChange ℚ).Δ = 1 := by
    have h1 : (curve11a3.baseChange ℚ).Δ = algebraMap ℤ ℚ (-11) := by
      rw [WeierstrassCurve.baseChange, map_Δ, TauCeti.WorkedExamples.Δ_curve11a3]
    rw [h1, HeightOneSpectrum.valuation_eq_one_iff_notMem]
    intro h
    rw [neg_mem_iff] at h
    exact hv h
  have hE : (integralModel 𝒪[v.adicCompletion ℚ]
      ((curve11a3.baseChange ℚ).baseChange (v.adicCompletion ℚ))).IsElliptic := by
    rw [isElliptic_iff]
    exact (isUnit_integer_adicCompletion_iff_valuation_eq_one ℤ v
      (by rw [integralModel_Δ_eq, WeierstrassCurve.baseChange, map_Δ])).mpr hΔ'
  have : ((curve11a3.baseChange ℚ).baseChange (v.adicCompletion ℚ)).HasGoodReduction
      𝒪[v.adicCompletion ℚ] :=
    (hasGoodReduction_iff_isUnit_integralModel_Δ _ _).2 ((isElliptic_iff _).1 hE)
  exact (curve11a3.baseChange ℚ).tamagawaNumberAt_eq_one_of_hasGoodReduction v

/-- **Tate's algorithm stops at `I₁` over the integers of `ℚ₁₁`**, after the change of variables
`(1, 8, 0, 5)`. -/
theorem isTateTerminal_curve11a3_integer :
    (((⟨1, 8, 0, 5⟩ : VariableChange ℤ) • curve11a3).map
      (Int.castRingHom 𝒪[primeEleven.adicCompletion ℚ])).IsTateTerminal 11 (.I 1) := by
  have hirr := irreducible_eleven_integer
  have hdvd := (by norm_num : Nat.Prime 11).pow_dvd_intCast_iff
    (R := 𝒪[primeEleven.adicCompletion ℚ]) (.of_ne_zero (by exact_mod_cast hirr.ne_zero))
    (by exact_mod_cast hirr.not_isUnit)
  have h := (isTateTerminal_map_iff (W := (⟨1, 8, 0, 5⟩ : VariableChange ℤ) • curve11a3)
    (ϖ := (11 : ℤ)) (Int.castRingHom 𝒪[primeEleven.adicCompletion ℚ]) (s := .I 1)
    (fun n x => by simpa using hdvd n x)).2
    (by
      simp only [isTateTerminal_I_add_one, variableChange_def, Δ, b₂, b₄, b₆, b₈]
      norm_num)
  simpa using h

/-- **`c₁₁(11a3) = 1`.** -/
theorem tamagawaNumberAt_curve11a3_primeEleven :
    (curve11a3.baseChange ℚ).tamagawaNumberAt primeEleven = 1 := by
  classical
  let Kv := primeEleven.adicCompletion ℚ
  let O := 𝒪[primeEleven.adicCompletion ℚ]
  let C₀ : VariableChange ℤ := ⟨1, 8, 0, 5⟩
  let W₀ : WeierstrassCurve O := (C₀ • curve11a3).map (Int.castRingHom O)
  have hϖ : IsLocalRing.maximalIdeal O = Ideal.span {(11 : O)} :=
    irreducible_eleven_integer.maximalIdeal_eq
  have hW : W₀.baseChange Kv =
      (C₀.map (algebraMap ℤ Kv)) • ((curve11a3.baseChange ℚ).baseChange Kv) := by
    have e1 : (algebraMap O Kv).comp (Int.castRingHom O) = algebraMap ℤ Kv := RingHom.ext_int _ _
    have e2 : (algebraMap ℚ Kv).comp (algebraMap ℤ ℚ) = algebraMap ℤ Kv := RingHom.ext_int _ _
    simp only [W₀, WeierstrassCurve.baseChange, WeierstrassCurve.map_map, e1, e2,
      WeierstrassCurve.map_variableChange]
  rw [tamagawaNumberAt_def, ← tamagawaNumber_smul _ _ (C₀.map (algebraMap ℤ Kv)), ← hW]
  have : IsIntegral O (W₀.baseChange Kv) := ⟨W₀, rfl⟩
  have hint : integralModel O (W₀.baseChange Kv) = W₀ := integralModel_eq_of_baseChange_eq rfl
  have : HenselianLocalRing (valuation (primeEleven.adicCompletion ℚ)).valuationSubring :=
    inferInstanceAs (HenselianLocalRing 𝒪[primeEleven.adicCompletion ℚ])
  have : Finite (IsLocalRing.ResidueField
      (valuation (primeEleven.adicCompletion ℚ)).valuationSubring) :=
    inferInstanceAs (Finite 𝓀[primeEleven.adicCompletion ℚ])
  have : (W₀.baseChange Kv).IsElliptic := by
    rw [hW]
    infer_instance
  have hterm : (integralModel O (W₀.baseChange Kv)).IsTateTerminal 11 (.I 1) := by
    rw [hint]
    exact isTateTerminal_curve11a3_integer
  rw [tamagawaNumber_eq_tateLocalIndex (W₀.baseChange Kv)
    (valuation (primeEleven.adicCompletion ℚ)) hϖ (s := .I 1) hterm]
  change (integralModel O (W₀.baseChange Kv)).tateLocalIndex 11 (.I 1) = 1
  rw [hint]
  exact tateLocalIndex_I_one

/-- **The Tamagawa product of `11a3` is 1.** -/
theorem tamagawaProduct_curve11a3 : (curve11a3.baseChange ℚ).tamagawaProduct (R := ℤ) = 1 := by
  rw [tamagawaProduct_eq_prod _ {primeEleven} fun v hv =>
    tamagawaNumberAt_curve11a3_of_notMem v fun h =>
      hv (Finset.mem_singleton.2 (eq_primeEleven_of_mem v h)), Finset.prod_singleton,
    tamagawaNumberAt_curve11a3_primeEleven]

end Tamagawa

/-- `y² + y = x³ − x²` is globally minimal: `Δ = −11` and `c₄ = 16` are coprime. -/
theorem isGlobalMinimal_curve11a3 :
    WeierstrassCurve.IsGlobalMinimal ℤ (curve11a3.baseChange ℚ) := by
  refine WeierstrassCurve.isGlobalMinimal_baseChange_of_isCoprime (O := ℤ) curve11a3 ?_
  have hc₄ : curve11a3.c₄ = 16 := by
    simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  rw [TauCeti.WorkedExamples.Δ_curve11a3, hc₄, Int.isCoprime_iff_gcd_eq_one]
  norm_num

/-! ## The real place: `φ` is onto on real points, with kernel of order 5 -/

section Real

open TauTrack.BSDLadder.Velu11 TauTrack.S52 TauTrack.Szpiro.SelmerDual

/-- Points transported along an injective ring homomorphism: the transport is injective. -/
theorem mapAlong_injective {R S : Type*} [CommRing R] [CommRing S] {W : WeierstrassCurve R}
    (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (Affine.Point.mapAlong f hf : W.toAffine.Point → (W.map f).toAffine.Point) := by
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hPQ
  · rfl
  · simp [Affine.Point.mapAlong] at hPQ
  · simp [Affine.Point.mapAlong] at hPQ
  · simp only [Affine.Point.mapAlong, Affine.Point.some.injEq] at hPQ
    obtain ⟨hx, hy⟩ := hPQ
    cases hf hx
    cases hf hy
    rfl

/-- Vélu's isogeny `φ : 11a3 → 11a1` over `ℝ`. -/
noncomputable abbrev phi11Real := phi11.map (algebraMap ℚ ℝ)

/-- `Ψ₂Sq(11a1) = 4x³ − 4x² − 40x − 79` over `ℝ`. -/
theorem eval_Ψ₂Sq_W1Real (t : ℝ) :
    (W1.map (algebraMap ℚ ℝ)).Ψ₂Sq.eval t = 4 * t ^ 3 - 4 * t ^ 2 - 40 * t - 79 := by
  simp [WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

/-- **`φ` is onto on real points**: `11a1(ℝ)` lies over `[e, ∞)`, `e` the one real root of
`4x³ − 4x² − 40x − 79`, and TauCeti's `mem_range_pointMapHom_of_le_xCoord` covers it. -/
theorem range_pointMapHom_phi11Real_eq_top :
    (Hom.ofIsogeny phi11Real).pointMapHom.range = ⊤ := by
  classical
  obtain ⟨e, he, hpos⟩ :=
    WeierstrassCurve.Affine.exists_isRoot_Ψ₂Sq_and_forall_lt_pos_eval (W1.map (algebraMap ℚ ℝ))
  have he0 : 4 * e ^ 3 - 4 * e ^ 2 - 40 * e - 79 = 0 := by
    rw [← eval_Ψ₂Sq_W1Real]
    exact he
  have he4 : (41 : ℝ) / 10 ≤ e := by
    by_contra h
    have := hpos (not_le.mp h)
    rw [eval_Ψ₂Sq_W1Real] at this
    norm_num at this
  rw [eq_top_iff]
  rintro P -
  rcases eq_or_ne P 0 with rfl | hP
  · exact zero_mem _
  obtain ⟨x, y, h, rfl⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hP
  refine mem_range_pointMapHom_of_le_xCoord phi11Real hpos ?_
  rw [WeierstrassCurve.Affine.Point.xCoord_some]
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hnn := (WeierstrassCurve.Affine.exists_equation_iff_nonneg_eval_Ψ₂Sq
    (W := W1.map (algebraMap ℚ ℝ))).mp ⟨y, h.1⟩
  rw [eval_Ψ₂Sq_W1Real] at hnn
  have hQ : 0 < (2 * x + e - 1) ^ 2 + 3 * e ^ 2 - 2 * e - 41 := by
    nlinarith [sq_nonneg (2 * x + e - 1)]
  nlinarith [mul_pos (sub_pos.mpr hlt) hQ]

/-- Every rational point of `11a3` is in the kernel of `φ`: `φ(11a3(ℚ)) = 0`. -/
theorem pointMap_phi11_eq_zero (P : W3.Point) : (Hom.ofIsogeny phi11).pointMap P = 0 := by
  have h : (Hom.ofIsogeny phi11).pointMapHom P ∈ (Hom.ofIsogeny phi11).pointMapHom.range :=
    ⟨P, rfl⟩
  rw [range_pointMapHom_phi11_eq_bot, AddSubgroup.mem_bot] at h
  rwa [Hom.pointMapHom_apply] at h

/-- **The real kernel of `φ` has 5 points**: it contains the 5 rational points of `11a3`, and over
`ℂ` the kernel has `deg φ = 5` points. -/
theorem natCard_ker_phi11Real : Nat.card (Hom.ofIsogeny phi11Real).pointMapHom.ker = 5 := by
  classical
  have hfin : Finite (Hom.ofIsogeny phi11Real).pointMapHom.ker :=
    (Hom.ofIsogeny phi11Real).finite_ker_pointMapHom (Hom.ofIsogeny_ne_zero _)
  apply le_antisymm
  · -- the real kernel injects into the complex kernel, of order `deg φ = 5`
    let fC := algebraMap ℝ ℂ
    let φC := phi11Real.map fC
    have hdeg : φC.degree = 5 := by
      simp only [φC, phi11Real, Isogeny.degree_map, degree_phi11]
    let ι : (Hom.ofIsogeny phi11Real).pointMapHom.ker → φC.toPointHom.ker := fun P ↦
      ⟨Affine.Point.mapAlong fC fC.injective P.1, by
        rw [AddMonoidHom.mem_ker, ← Hom.pointMap_ofIsogeny_eq_toPointHom, ← Hom.ofIsogeny_map,
          Hom.pointMap_map, (Hom.mem_ker_pointMapHom_iff _ _).mp P.2,
          Affine.Point.mapAlong_zero]⟩
    have hι : Function.Injective ι := fun P Q hPQ ↦
      Subtype.ext (mapAlong_injective fC fC.injective (congrArg Subtype.val hPQ))
    calc Nat.card (Hom.ofIsogeny phi11Real).pointMapHom.ker ≤ Nat.card φC.toPointHom.ker :=
          Nat.card_le_card_of_injective ι hι
      _ = 5 := by rw [Isogeny.card_ker_toPointHom_eq_degree, hdeg]
  · -- the five rational points of `11a3` lie in the real kernel
    let fR := algebraMap ℚ ℝ
    let ι : W3.Point → (Hom.ofIsogeny phi11Real).pointMapHom.ker := fun P ↦
      ⟨Affine.Point.mapAlong fR fR.injective P, by
        rw [Hom.mem_ker_pointMapHom_iff, ← Hom.ofIsogeny_map, Hom.pointMap_map,
          pointMap_phi11_eq_zero, Affine.Point.mapAlong_zero]⟩
    have hι : Function.Injective ι := fun P Q hPQ ↦
      mapAlong_injective fR fR.injective (congrArg Subtype.val hPQ)
    calc 5 = Nat.card W3.Point := card_point_curve11a3.symm
      _ ≤ _ := Nat.card_le_card_of_injective ι hι

/-- **The real Kummer ratio of `φ` is `1/5`.** -/
theorem realKummerRatio_phi11 : phi11.realKummerRatio = 1 / 5 := by
  classical
  rw [realKummerRatio_def, kummerRatio_def]
  change ((Hom.ofIsogeny phi11Real).pointMapHom.range.index : ℚ) /
    Nat.card (Hom.ofIsogeny phi11Real).pointMapHom.ker = 1 / 5
  rw [range_pointMapHom_phi11Real_eq_top, AddSubgroup.index_top, natCard_ker_phi11Real]
  norm_num

end Real

/-! ## The BSD quotient and BSD for `11a3` -/

section BSD

open TauTrack.BSDLadder.Velu11 TauTrack.S52 TauTrack.Linkups.Isogeny11

/-- **`Ω(11a3) = 5 Ω(11a1)`**: the real place of Cassels' formula, with `φ^*ω₁ = ω₃` and
real Kummer ratio `1/5`. -/
theorem minimalRealPeriod_curve11a3 :
    (curve11a3.baseChange ℚ).minimalRealPeriod =
      5 * (curve11a2.baseChange ℚ).minimalRealPeriod := by
  have h := abs_mul_minimalRealPeriod_mul_realKummerRatio_of_isGlobalMinimal phi11
    TauTrack.Szpiro.Tamagawa.pullbackDifferential_phi11_eq_one_smul isGlobalMinimal_curve11a3
    TauTrack.Szpiro.isGlobalMinimal_E11Q
  rw [realKummerRatio_phi11] at h
  push_cast at h
  linarith

/-- **The BSD quotients of `11a3` and `11a1` agree**: `Ω(11a3) · 1 · 1 · 1 / 5² = Ω(11a1) / 5`. -/
theorem bsdQuotient_curve11a3 :
    (curve11a3.baseChange ℚ).bsdQuotient = (curve11a2.baseChange ℚ).bsdQuotient := by
  have hreg : (curve11a3.baseChange ℚ).toAffine.regulator = 1 := by
    refine Affine.regulator_eq_one_of_finrank_eq_zero
      (W := (curve11a3.baseChange ℚ).toAffine) ?_
    have hle := Submodule.finrank_quotient_le
      (Submodule.torsion ℤ (curve11a3.baseChange ℚ).toAffine.Point)
    rw [TauTrack.S52.finrank_point_curve11a3] at hle
    exact Nat.le_zero.1 hle
  have hsha : Nat.card (curve11a3.baseChange ℚ).sha = 1 := by
    rw [sha_curve11a3_eq_bot]
    exact AddSubgroup.card_bot
  rw [bsdQuotient_def, hreg, tamagawaProduct_curve11a3, TauCeti.WorkedExamples.card_torsion_curve11a3,
    hsha, minimalRealPeriod_curve11a3, TauTrack.Index11.bsdQuotient_curve11a2_eq_period_div_five]
  push_cast
  ring

/-- **The Birch–Swinnerton-Dyer conjecture for `11a3`** (`y² + y = x³ − x²`), in TauCeti's form,
with no hypotheses. -/
theorem birchSwinnertonDyer_curve11a3 : (curve11a3.baseChange ℚ).BirchSwinnertonDyer :=
  (birchSwinnertonDyer_iff_of_bsdQuotient_eq phi11 (by intros; exact bsdQuotient_curve11a3)).2
    TauTrack.Index11.birchSwinnertonDyer_curve11a2

/-- `L(11a3, s)` is entire: it is `L(11a1, s)`. -/
theorem exists_isContinuationOn_univ_curve11a3 :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ (curve11a3.baseChange ℚ).LFunction) F Set.univ := by
  obtain ⟨F, hF⟩ :=
    TauTrack.BSDLadder.Level11BSDConsolidation.exists_isContinuationOn_univ_curve11a2
  exact ⟨F, by rwa [phi11.LFunction_eq]⟩

/-- **Unconditional strong Birch–Swinnerton-Dyer conjecture for `11a3`**, in the vocabulary of
`formal-conjectures`. -/
theorem strongBSD_curve11a3 :
    TauTrack.BSDBridge.FormalConjectures.StrongBSD (curve11a3.baseChange ℚ).toAffine :=
  TauTrack.BSDBridge.strongBSD_of_birchSwinnertonDyer (curve11a3.baseChange ℚ)
    birchSwinnertonDyer_curve11a3 exists_isContinuationOn_univ_curve11a3

end BSD

end TauTrack.Linkups.BSD11a3
