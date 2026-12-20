/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.CongruentDescent.RankBound

/-!
# `Ш[φ]` and `Ш[φ̂]` from a sharp descent

`KernelDescent.lean` bounds the Kummer image of `ψ̂` by the set `S` of squarefree `d ∣ b` with an
everywhere locally soluble quartic. The same argument bounds the whole Selmer group
(`finite_selmerGroup_dual_of_quartic`): every Selmer class has a squarefree representative in `S`.
With Tau Ceti's exact `φ`-descent sequence

  `0 → E₂(ℚ) ⧸ φ(E₁(ℚ)) → Sel_φ → Ш(E₁)[φ] → 0`

(`kummerSelmerMap_injective`, `exact_kummerSelmerMap_selmerShaMap`, `selmerShaMap_surjective`),
a Kummer image as large as `S` fills the Selmer group, and `Ш(E₁)[φ] = 0`
(`shafarevichTateGroupKer_dual_eq_bot`).

For `E = E_{a,b}`, `b` not a square, and `φ = twoIsogeny a b : E → E'`: if the rank bound
`2^r · #E(ℚ)[2] ≤ #S₁ · #S₂` of `two_pow_finrank_mul_natCard_le` is an equality, both Kummer
images are as large as their bounds, so **`Ш(E)[φ] = 0` and `Ш(E')[φ̂] = 0`**
(`shafarevichTateGroupKer_twoIsogeny_eq_bot`). Since `φ̂ ∘ φ = [2]`, this gives **`Ш(E)[2] = 0`**
(`eq_zero_of_two_nsmul_of_shafarevichTateGroupKer`).

This is the classical bookkeeping of descent via 2-isogeny (Silverman, *The Arithmetic of
Elliptic Curves*, X.4 and X.6, recalled).
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain Module
open TauCeti TauCeti.Isogeny TauCeti.ContCohomology TauCeti.GlobalNumberFields
open TauTrack.IsogenyBSD

namespace TauTrack.CongruentDescent

/-! ### `Ш[2]` from `Ш[φ]` and `Ш[φ̂]` -/

/-- **`Ш[2] = 0` from the two isogeny kernels**: for `φ : W₁ → W₂` of degree `2`, if `φ` and `φ̂`
are injective on Shafarevich–Tate groups, then `Ш(W₁)` has no element of order `2`. -/
theorem eq_zero_of_two_nsmul_of_shafarevichTateGroupKer {K : Type*} [Field K]
    {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic] {ι : Type*} {L : ι → Type*}
    [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    (φ : Isogeny W₁.toAffine W₂.toAffine) (hdeg : φ.degree = 2)
    (τ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (L i))
    (h₁ : φ.shafarevichTateGroupKer τ = ⊥) (h₂ : φ.dual.shafarevichTateGroupKer τ = ⊥)
    (c : W₁.shafarevichTateGroup τ) (hc : 2 • c = 0) : c = 0 := by
  rw [shafarevichTateGroupKer_eq_ker_shafarevichTateMap] at h₁ h₂
  have h1 : (Hom.ofIsogeny φ.dual).shafarevichTateMap τ
      ((Hom.ofIsogeny φ).shafarevichTateMap τ c) = 0 := by
    rw [← Hom.dual_ofIsogeny, Hom.dual_shafarevichTateMap_shafarevichTateMap,
      Hom.degree_ofIsogeny, hdeg, hc]
  have h2 : (Hom.ofIsogeny φ).shafarevichTateMap τ c = 0 := by
    have hmem : (Hom.ofIsogeny φ).shafarevichTateMap τ c ∈
        ((Hom.ofIsogeny φ.dual).shafarevichTateMap τ).ker := h1
    rw [h₂] at hmem
    exact hmem
  have hmem : c ∈ ((Hom.ofIsogeny φ).shafarevichTateMap τ).ker := h2
  rw [h₁] at hmem
  exact hmem

section General

variable {a b : ℤ} {W : WeierstrassCurve ℚ} [W.IsElliptic] [(twoTorsionCurveQ a b).IsElliptic]

/-- **The Selmer group of `ψ̂` is bounded by the locally soluble quartics**: if `S` contains every
nonzero squarefree `d ∣ b` whose quartic `N² = d M⁴ + a M² e² + (b / d) e⁴` is soluble in every
completion of `ℚ`, then `Sel_{ψ̂}` is finite with at most `#S` elements, for every choice of
embeddings `τ`. -/
theorem finite_selmerGroup_dual_of_quartic (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    {ψ : Isogeny (twoTorsionCurveQ a b).toAffine W.toAffine} (hdeg : ψ.degree = 2)
    (hker : (Hom.ofIsogeny ψ).pointMap (T0 a b hb) = 0)
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)
    (S : Finset ℤ)
    (hS : ∀ d : ℤ, Squarefree d → d ≠ 0 → d ∣ b →
      (∀ v : Place ℚ,
        ∃ M e N : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
          N ^ 2 = (d : v.Completion) * M ^ 4 + (a : v.Completion) * M ^ 2 * e ^ 2 +
            ((b : v.Completion) / (d : v.Completion)) * e ^ 4) →
      d ∈ S) :
    Finite (ψ.dual.selmerGroup τ) ∧ Nat.card (ψ.dual.selmerGroup τ) ≤ S.card := by
  classical
  have hmemS : ∀ c ∈ ψ.dual.selmerGroup τ,
      squarefreeRep (Additive.toMul (kerKummerEquivQ ψ hdeg c)) ∈ S := by
    intro c hsel
    set x := Additive.toMul (kerKummerEquivQ ψ hdeg c)
    set d := squarefreeRep x
    have hsq : Squarefree d := squarefree_squarefreeRep x
    have hd0 : d ≠ 0 := squarefreeRep_ne_zero x
    let dQ : ℚˣ := Units.mk0 (d : ℚ) (Int.cast_ne_zero.mpr hd0)
    have hcd : kerKummerEquivQ ψ hdeg c = Additive.ofMul (QuotientGroup.mk dQ) := by
      rw [mk_squarefreeRep x]; rfl
    have hloc := (mem_selmerGroup_dual_iff hb hd hdeg hker τ c dQ hcd).mp hsel
    have hloc' : ∀ v : Place ℚ,
        ∃ M e N : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
          N ^ 2 = (d : v.Completion) * M ^ 4 + (a : v.Completion) * M ^ 2 * e ^ 2 +
            ((b : v.Completion) / (d : v.Completion)) * e ^ 4 := by
      intro v
      simpa [dQ] using hloc v
    exact hS d hsq hd0 (dvd_of_forall_quartic hb hd hsq hd0 fun v ↦ hloc' (Sum.inl v)) hloc'
  let f : ψ.dual.selmerGroup τ → S := fun c ↦
    ⟨squarefreeRep (Additive.toMul (kerKummerEquivQ ψ hdeg c.1)), hmemS c.1 c.2⟩
  have hf : Function.Injective f := fun c₁ c₂ h ↦ Subtype.ext <|
    (kerKummerEquivQ ψ hdeg).injective <| Additive.toMul.injective <|
      squarefreeRep_injective (congrArg Subtype.val h)
  have hfin : Finite (ψ.dual.selmerGroup τ) := Finite.of_injective f hf
  refine ⟨hfin, ?_⟩
  calc Nat.card (ψ.dual.selmerGroup τ)
      ≤ Nat.card S := Nat.card_le_card_of_injective f hf
    _ = S.card := Nat.card_eq_fintype_card.trans (Fintype.card_coe S)

/-- **`Ш[ψ̂] = 0` from a sharp descent**: if the index `[E_{a,b}(ℚ) : ψ̂(W(ℚ))]` is at least `#S`,
with `S` as in `finite_selmerGroup_dual_of_quartic`, then the Kummer map fills the Selmer group of
`ψ̂` and the kernel of `ψ̂` on `Ш(W)` is trivial. -/
theorem shafarevichTateGroupKer_dual_eq_bot (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    {ψ : Isogeny (twoTorsionCurveQ a b).toAffine W.toAffine} (hdeg : ψ.degree = 2)
    (hker : (Hom.ofIsogeny ψ).pointMap (T0 a b hb) = 0)
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)
    (S : Finset ℤ)
    (hS : ∀ d : ℤ, Squarefree d → d ≠ 0 → d ∣ b →
      (∀ v : Place ℚ,
        ∃ M e N : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
          N ^ 2 = (d : v.Completion) * M ^ 4 + (a : v.Completion) * M ^ 2 * e ^ 2 +
            ((b : v.Completion) / (d : v.Completion)) * e ^ 4) →
      d ∈ S)
    (hcard : S.card ≤ (Hom.ofIsogeny ψ.dual).pointMapHom.range.index) :
    ψ.dual.shafarevichTateGroupKer τ = ⊥ := by
  classical
  let _ : Algebra.IsSeparable ψ.dual.fieldPullback.fieldRange W.toAffine.FunctionField :=
    (ψ.dual.isSeparable_dual_and_self_iff.mpr (by rw [Isogeny.degree_dual, hdeg]; norm_num)).2
  obtain ⟨hfin, hle⟩ := finite_selmerGroup_dual_of_quartic hb hd hdeg hker τ S hS
  have hinj := ψ.dual.kummerSelmerMap_injective τ
  have hbij : Function.Bijective (ψ.dual.kummerSelmerMap τ) := by
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨hinj, le_antisymm ?_ ?_⟩
    · exact Nat.card_le_card_of_injective _ hinj
    · exact hle.trans hcard
  rw [AddSubgroup.eq_bot_iff_forall]
  intro x hx
  obtain ⟨s, hs⟩ := ψ.dual.selmerShaMap_surjective τ ⟨x, hx⟩
  obtain ⟨q, rfl⟩ := hbij.2 s
  have h0 : ψ.dual.selmerShaMap τ (ψ.dual.kummerSelmerMap τ q) = 0 :=
    (ψ.dual.exact_kummerSelmerMap_selmerShaMap τ _).mpr ⟨q, rfl⟩
  rw [h0] at hs
  exact (congrArg Subtype.val hs).symm

end General

/-! ### `E_{a,b}` and `twoIsogeny a b` -/

/-- **`Ш(E)[φ] = 0` and `Ш(E')[φ̂] = 0` when the 2-isogeny descent is sharp**: for
`E = E_{a,b}`, `b` not a square, `φ = twoIsogeny a b : E → E'`, and `S₁`, `S₂` as in
`two_pow_finrank_mul_natCard_le`, if `#S₁ · #S₂ ≤ 2^{rank E(ℚ)} · #E(ℚ)[2]` then both isogeny
kernels on the Shafarevich–Tate groups are trivial, for every choice of embeddings `τ`. -/
theorem shafarevichTateGroupKer_twoIsogeny_eq_bot (a b : ℤ) (hb : b ≠ 0)
    (hd : a ^ 2 - 4 * b ≠ 0) (hnsq : ¬ IsSquare (b : ℚ)) (S₁ S₂ : Finset ℤ)
    (hS₁ : ∀ d : ℤ, Squarefree d → d ≠ 0 → d ∣ b →
      (∀ v : Place ℚ, ∃ M e N : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
          N ^ 2 = (d : v.Completion) * M ^ 4 + (a : v.Completion) * M ^ 2 * e ^ 2 +
            ((b : v.Completion) / (d : v.Completion)) * e ^ 4) →
      d ∈ S₁)
    (hS₂ : ∀ d : ℤ, Squarefree d → d ≠ 0 → d ∣ a ^ 2 - 4 * b →
      (∀ v : Place ℚ, ∃ M e N : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
          N ^ 2 = (d : v.Completion) * M ^ 4 + ((-2 * a : ℤ) : v.Completion) * M ^ 2 * e ^ 2 +
            (((a ^ 2 - 4 * b : ℤ) : v.Completion) / (d : v.Completion)) * e ^ 4) →
      d ∈ S₂)
    (hcard : S₁.card * S₂.card ≤ 2 ^ finrank ℤ (twoTorsionCurveQ a b).toAffine.Point *
          Nat.card (nsmulAddMonoidHom (α := (twoTorsionCurveQ a b).toAffine.Point) 2).ker)
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    letI := isElliptic_twoTorsionCurveQ hb hd
    letI := isElliptic_twoIsogenyTarget hb hd
    (twoIsogeny a b hb hd).shafarevichTateGroupKer τ = ⊥ ∧
      (twoIsogeny a b hb hd).dual.shafarevichTateGroupKer τ = ⊥ := by
  have := isElliptic_twoTorsionCurveQ hb hd
  have := isElliptic_twoIsogenyTarget hb hd
  set φ := twoIsogeny a b hb hd
  have hd' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    have : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = 16 * b := by ring
    rw [this]; exact mul_ne_zero (by norm_num) hb
  have hdegφ : φ.degree = 2 := degree_twoIsogeny a b hb hd
  have hdegφ' : φ.dual.degree = 2 := by rw [Isogeny.degree_dual, hdegφ]
  have _ : Algebra.IsSeparable φ.dual.fieldPullback.fieldRange
      (twoIsogenyTarget a b).toAffine.FunctionField :=
    (φ.dual.isSeparable_dual_and_self_iff.mpr (by rw [hdegφ']; norm_num)).2
  have _ : Algebra.IsSeparable φ.dual.dual.fieldPullback.fieldRange
      (twoTorsionCurveQ a b).toAffine.FunctionField :=
    (φ.dual.dual.isSeparable_dual_and_self_iff.mpr (by
      rw [Isogeny.degree_dual, hdegφ']; norm_num)).2
  obtain ⟨h₁pos, h₁le⟩ := natCard_range_kummerMap_dual_le hb hd hdegφ
    (pointMap_twoIsogeny_T0 a b hb hd) S₁ hS₁
  obtain ⟨h₂pos, h₂le⟩ := natCard_range_kummerMap_dual_le (a := -2 * a) (b := a ^ 2 - 4 * b)
    (W := twoTorsionCurveQ a b) hd hd' hdegφ'
    (pointMap_dual_twoIsogeny_T0 a b hb hd hnsq) S₂ hS₂
  have hi₁ : (Hom.ofIsogeny φ.dual).pointMapHom.range.index =
      Nat.card φ.dual.kummerMap.range := (Isogeny.natCard_range_kummerMap φ.dual).symm
  have hi₂ : (Hom.ofIsogeny φ.dual.dual).pointMapHom.range.index =
      Nat.card φ.dual.dual.kummerMap.range := (Isogeny.natCard_range_kummerMap φ.dual.dual).symm
  have hdvd := index_range_nsmul_degree_dvd φ.dual hdegφ'
  have := Affine.fg_point_of_numberField (W := (twoTorsionCurveQ a b).toAffine)
  rw [AddSubgroup.index_range_nsmul_of_fg, hi₁, hi₂] at hdvd
  have hprod_pos : 0 < Nat.card φ.dual.kummerMap.range * Nat.card φ.dual.dual.kummerMap.range :=
    Nat.mul_pos h₁pos h₂pos
  have hprod : S₁.card * S₂.card ≤
      Nat.card φ.dual.kummerMap.range * Nat.card φ.dual.dual.kummerMap.range :=
    hcard.trans (Nat.le_of_dvd hprod_pos hdvd)
  have e₁ : S₁.card ≤ Nat.card φ.dual.kummerMap.range :=
    Nat.le_of_mul_le_mul_right (hprod.trans (Nat.mul_le_mul_left _ h₂le))
      (h₂pos.trans_le h₂le)
  have e₂ : S₂.card ≤ Nat.card φ.dual.dual.kummerMap.range :=
    Nat.le_of_mul_le_mul_left (hprod.trans (Nat.mul_le_mul_right _ h₁le))
      (h₁pos.trans_le h₁le)
  refine ⟨?_, ?_⟩
  · have h := shafarevichTateGroupKer_dual_eq_bot (a := -2 * a) (b := a ^ 2 - 4 * b)
      (W := twoTorsionCurveQ a b) hd hd' hdegφ' (pointMap_dual_twoIsogeny_T0 a b hb hd hnsq) τ
      S₂ hS₂ (by rw [hi₂]; exact e₂)
    rwa [Isogeny.dual_dual] at h
  · exact shafarevichTateGroupKer_dual_eq_bot hb hd hdegφ (pointMap_twoIsogeny_T0 a b hb hd) τ
      S₁ hS₁ (by rw [hi₁]; exact e₁)

end TauTrack.CongruentDescent
