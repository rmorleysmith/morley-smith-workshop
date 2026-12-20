module

public import TauTrack.BSDBridge.Main
public import TauTrack.Szpiro.SelmerBound11
public import TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Isogeny
public import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Isogeny

/-!
# Weak BSD along isogenies, and `Ш(11a3) = 0`

**Weak BSD is an isogeny invariant** (`weakBSD_iff_of_isogeny`). For an isogeny `φ : E₁ → E₂` of
elliptic curves over `ℚ`, the `L`-series agree (TauCeti `Isogeny.LFunction_eq`, Euler factor by
Euler factor) and so do the Mordell–Weil ranks (TauCeti `Hom.finrank_pointModTorsion_eq`: `φ` and
`φ̂` are injective modulo torsion). So the statement `WeakBSD` of `formal-conjectures` holds for
`E₁` if and only if it holds for `E₂`. This is the rank half of TauCeti's
`birchSwinnertonDyer_iff_of_bsdQuotient_eq`, in the vocabulary of `BSDBridge`; the full form,
`strongBSD_iff_of_isogeny`, asks in addition for equal BSD quotients.

**A Selmer criterion for `Ш = 0`** (`sha_eq_bot_of_card_selmerGroup_eq_index`). For an isogeny
`φ : E₁ → E₂` over a number field `K` with `Ш(E₂/K) = 0`, if the `φ`-Selmer group has exactly the
order of the image of `E₂(K)/φ(E₁(K))`, then `Ш(E₁/K) = 0`. The proof is the two descent
sequences of TauCeti: `#Sel_φ = [E₂(K) : φE₁(K)] · #Ш(E₁)[φ]` (`Isogeny.card_selmerGroup`) and
`#Ш(E₁) = #Ш(E₁)[φ] · #φ(Ш(E₁))` (`Isogeny.card_sha_eq_card_shafarevichTateGroupKer_mul`); the
image `φ(Ш(E₁))` lies in `Ш(E₂) = 0`.

**At level 11.** For Vélu's 5-isogeny `φ : 11a3 → 11a1` (`BSDLadder.Velu11.phi11`):
`#Sel_φ(11a3) = 5` (`Szpiro.SelmerDual.natCard_selmerGroup_phi11`), `φ(11a3(ℚ)) = 0` and
`#11a1(ℚ) = 5`, and `Ш(11a1) = 0` (`Index11.sha_curve11a2_eq_bot`). Hence

* `Ш(11a3) = 0` (`sha_curve11a3_eq_bot`), and the same for the `formal-conjectures` group
  (`tateShafarevich_curve11a3_eq_bot`);
* weak BSD for `11a3` (`weakBSD_curve11a3`), from weak BSD for `11a1` (`BSDBridge.weakBSD_curve11a1`).

The descent is the classical 5-isogeny descent on `X₀(11)` (Cassels 1965), read in the direction
`11a3 → 11a1`: `Ш(11a3)[φ] = Sel_φ(11a3)/δ(11a1(ℚ)) = 0`.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.Isogeny
open TauCeti.WorkedExamples (curve11a2 curve11a3)
open TauTrack.BSDBridge TauTrack.BSDBridge.FormalConjectures

namespace TauTrack.Linkups.Isogeny11

/-! ## Weak BSD along an isogeny -/

/-- **Weak BSD is an isogeny invariant over `ℚ`.** -/
theorem weakBSD_iff_of_isogeny {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : Isogeny E₁.toAffine E₂.toAffine) :
    WeakBSD E₁.toAffine ↔ WeakBSD E₂.toAffine := by
  have hL : E₁.LFunction = E₂.LFunction := φ.LFunction_eq
  have hrank : Module.finrank ℤ E₁.toAffine.Point = Module.finrank ℤ E₂.toAffine.Point := by
    rw [← finrank_quotient_eq_of_le_torsion (M' := Submodule.torsion ℤ E₁.toAffine.Point) le_rfl,
      ← finrank_quotient_eq_of_le_torsion (M' := Submodule.torsion ℤ E₂.toAffine.Point) le_rfl]
    exact Hom.finrank_pointModTorsion_eq (f := Hom.ofIsogeny φ) (Hom.ofIsogeny_ne_zero φ)
  have hS : WeierstrassCurve.LSeries E₁ = WeierstrassCurve.LSeries E₂ := by
    funext s
    simp only [WeierstrassCurve.LSeries, hL]
  unfold WeakBSD HasMeromorphicContinuation
  constructor
  · rintro ⟨L, ⟨hm, hLs⟩, hord⟩
    exact ⟨L, ⟨hm, fun s hs ↦ (hLs s hs).trans (congrFun hS s)⟩, hord.trans (by rw [hrank])⟩
  · rintro ⟨L, ⟨hm, hLs⟩, hord⟩
    exact ⟨L, ⟨hm, fun s hs ↦ (hLs s hs).trans (congrFun hS s).symm⟩, hord.trans (by rw [hrank])⟩

/-- **Strong BSD along an isogeny over `ℚ`**: if `L(E₂, s)` is entire and the BSD quotients agree
(whenever both `Ш` are finite), strong BSD holds for `E₁` if and only if it holds for `E₂`. With
TauCeti's `birchSwinnertonDyer_iff_of_bsdQuotient_eq`, in the vocabulary of `formal-conjectures`. -/
theorem strongBSD_iff_of_isogeny {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : Isogeny E₁.toAffine E₂.toAffine)
    (hcont : ∃ F, LSeries.IsContinuationOn ((↑) ∘ E₂.LFunction) F Set.univ)
    (h : ∀ [Finite E₁.sha] [Finite E₂.sha], E₁.bsdQuotient = E₂.bsdQuotient) :
    StrongBSD E₁.toAffine ↔ StrongBSD E₂.toAffine := by
  have hcont₁ : ∃ F, LSeries.IsContinuationOn ((↑) ∘ E₁.LFunction) F Set.univ := by
    rwa [φ.LFunction_eq]
  rw [strongBSD_iff_birchSwinnertonDyer_and_finite_sha E₁ hcont₁,
    strongBSD_iff_birchSwinnertonDyer_and_finite_sha E₂ hcont,
    birchSwinnertonDyer_iff_of_bsdQuotient_eq φ h,
    (Hom.ofIsogeny φ).finite_sha_iff (Hom.ofIsogeny_ne_zero φ)]

/-! ## A Selmer criterion for `Ш = 0` along an isogeny -/

/-- **`Ш(E₁) = 0` from `Ш(E₂) = 0` and a sharp `φ`-Selmer group**: if
`#Sel_φ(E₁/K) = [E₂(K) : φ(E₁(K))]` and `Ш(E₂/K) = 0`, then `Ш(E₁/K) = 0`. -/
theorem sha_eq_bot_of_card_selmerGroup_eq_index {K : Type*} [Field K] [NumberField K]
    [DecidableEq K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W₁.toAffine W₂.toAffine)
    (τ : ∀ v : GlobalNumberFields.Place K,
      SeparableClosure K →ₐ[K] SeparableClosure v.Completion)
    (hsel : Nat.card (φ.selmerGroup τ) = (Hom.ofIsogeny φ).pointMapHom.range.index)
    (h₂ : W₂.sha = ⊥) : W₁.sha = ⊥ := by
  have hidx : (Hom.ofIsogeny φ).pointMapHom.range.index ≠ 0 := by
    have : AddGroup.FG W₂.toAffine.Point :=
      WeierstrassCurve.Affine.fg_point_of_numberField (W := W₂.toAffine)
    have := (Hom.ofIsogeny φ).finiteIndex_range_pointMapHom (Hom.ofIsogeny_ne_zero φ)
    exact AddSubgroup.FiniteIndex.index_ne_zero
  have hker : Nat.card (φ.shafarevichTateGroupKer τ) = 1 := by
    have h := φ.card_selmerGroup τ
    rw [hsel] at h
    exact (Nat.mul_eq_left hidx).mp h.symm
  have hrange : Nat.card (Hom.ofIsogeny φ).shaMap.range = 1 := by
    have : Subsingleton W₂.sha := by
      rw [h₂]
      infer_instance
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨inferInstance, ⟨0⟩⟩
  have h := φ.card_sha_eq_card_shafarevichTateGroupKer_mul τ
  rw [hker, hrange] at h
  exact AddSubgroup.eq_bot_of_card_eq _ h

/-! ## Level 11: `Ш(11a3) = 0` and weak BSD for `11a3` -/

open TauTrack.BSDLadder.Velu11 TauTrack.S52 TauTrack.Szpiro.SelmerDual TauTrack.Szpiro.ShaFive

/-- **`Ш(11a3) = 0`**, from `Ш(11a1) = 0` and `#Sel_φ(11a3) = 5 = #11a1(ℚ)`. -/
theorem sha_curve11a3_eq_bot : (curve11a3.baseChange ℚ).sha = ⊥ := by
  classical
  refine sha_eq_bot_of_card_selmerGroup_eq_index phi11 τ₀ ?_ TauTrack.Index11.sha_curve11a2_eq_bot
  rw [natCard_selmerGroup_phi11, range_pointMapHom_phi11_eq_bot, AddSubgroup.index_bot]
  exact card_point_curve11a2.symm

instance finite_sha_curve11a3 : Finite (curve11a3.baseChange ℚ).sha := by
  rw [sha_curve11a3_eq_bot]
  infer_instance

/-- **`Ш(11a3) = 0`** for the Tate–Shafarevich group of `formal-conjectures`. -/
theorem tateShafarevich_curve11a3_eq_bot :
    tateShafarevich (curve11a3.baseChange ℚ).toAffine = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro x hx
  have h0 : tateShafarevichEquivSha (curve11a3.baseChange ℚ) ⟨x, hx⟩ = 0 := by
    apply Subtype.ext
    set y := (tateShafarevichEquivSha (curve11a3.baseChange ℚ) ⟨x, hx⟩).val
    have hmem : y ∈ (curve11a3.baseChange ℚ).sha :=
      (tateShafarevichEquivSha (curve11a3.baseChange ℚ) ⟨x, hx⟩).property
    rw [sha_curve11a3_eq_bot, AddSubgroup.mem_bot] at hmem
    exact hmem
  exact congrArg Subtype.val
    ((tateShafarevichEquivSha (curve11a3.baseChange ℚ)).map_eq_zero_iff.mp h0)

/-- **Weak BSD for `11a3`** (`y² + y = x³ − x²`), in the vocabulary of `formal-conjectures`. -/
theorem weakBSD_curve11a3 : WeakBSD (curve11a3.baseChange ℚ).toAffine :=
  (weakBSD_iff_of_isogeny phi11).2 weakBSD_curve11a1

end TauTrack.Linkups.Isogeny11
