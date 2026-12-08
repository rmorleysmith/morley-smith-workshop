import TauTrack.BSDLadder.Velu11
import TauTrack.Szpiro.EichlerShimura11
import TauTrack.Szpiro.ManinLattice11
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Finite
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.NumberField

/-!
# `Ш(11a1)[5]` through the 5-isogenies: the descent sequences

Let `φ : 11a3 → 11a1` be Vélu's 5-isogeny with kernel `⟨(0, 0)⟩` (`Velu11.phi11`; kernel `ℤ/5`
with trivial Galois action) and `φ̂ : 11a1 → 11a3` its dual (kernel `μ₅`, by the Weil pairing).
Selmer groups are TauCeti's, with local conditions at every place of `ℚ`.

* `card_selmerGroup_eq_card_mul_card_torsionBy`: the `m`-descent sequence
  `0 → E(K)/mE(K) → Sel_m → Ш[m] → 0` (Silverman X.4.2) as an equation of orders.
* `card_selmerGroup_degree_le`: from the exact sequence `Sel_φ → Sel_{deg φ} → Sel_φ̂`
  (TauCeti's `exact_selmerGroupToTorsion_selmerGroupTorsionToDual`, after Schaefer–Stoll),
  `#Sel_{deg φ}(E₁) ≤ #Sel_φ(E₁) · #Sel_φ̂(E₂)`.
* `card_point_curve11a3`: `#11a3(ℚ) = 5` (rank 0 from S52, torsion from TauCeti).
* `card_selmerGroup_five_E11Q`, `torsionBy_sha_five_E11Q_iff`: **`#Sel₅(11a1) = 5 · #Ш(11a1)[5]`,
  so `Ш(11a1)[5] = 0` exactly when `#Sel₅(11a1) = 5`.**
* `card_selmerGroup_five_E11Q_le`: **`#Sel₅(11a1) ≤ #Sel_φ̂(11a1) · #Sel_φ(11a3)`.**
* `torsionBy_sha_five_E11Q_of_card_selmerGroup`: **`Ш(11a1)[5] = 0` as soon as
  `#Sel_φ̂(11a1) · #Sel_φ(11a3) ≤ 5`** (classically `#Sel_φ̂(11a1) = 1`, `#Sel_φ(11a3) = 5`).
* `birchSwinnertonDyer_11a1_of_selmer`: **BSD for 11a1 from the Selmer bound and `Ш[p] = 0` for
  the primes `p ∉ {2, 5}`**; modularity (`EichlerShimura11`), Manin's lattice input
  (`ManinLattice11`) and `Ш[2] = 0` (`Velu11`) are theorems.

The named input `#Sel_φ̂(11a1) · #Sel_φ(11a3) ≤ 5` is a statement about two finite groups of
Galois cohomology classes with explicit local conditions; it does not mention `Ш`. It is true:
`Sel_φ̂(11a1) ⊆ H¹(ℚ, μ₅) = ℚ*/ℚ*⁵` lies in the classes unramified outside `{5, 11}`, i.e. in
`⟨5, 11⟩`, and the local condition at 11 is trivial (Schaefer's formula with the Tamagawa
numbers `c₁₁(11a1) = 5`, `c₁₁(11a3) = 1`), while `5` is not a fifth power modulo 11; and
`Sel_φ(11a3) ⊆ Hom(G_ℚ, ℤ/5)` is the image of `11a1(ℚ) = ℤ/5`, the local condition at 5 being
the unramified line (good ordinary reduction, étale kernel). Classical links reached: the
`m`-descent and isogeny-descent sequences (Silverman X.4; Schaefer–Stoll 2004) through TauCeti's
Selmer framework and our Mordell–Weil groups at conductor 11.
-/

open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny TauCeti.GlobalNumberFields
open TauCeti.WorkedExamples (curve11a2 curve11a3)

namespace TauTrack.Szpiro.ShaFive

open TauTrack.S48 TauTrack.S52 TauTrack.BSDLadder.Velu11

/-! ### The two descent sequences as inequalities of orders -/

section General

variable {K : Type*} [Field K]

/-- **The `m`-descent sequence** `0 → E(K)/mE(K) → Sel_m → Ш[m] → 0` (Silverman X.4.2), as an
equation of orders: `#Sel_m = #(E(K)/mE(K)) · #Ш[m]`. -/
theorem card_selmerGroup_eq_card_mul_card_torsionBy [DecidableEq K] (W : WeierstrassCurve K)
    [W.IsElliptic] {ι : Type*} {L : ι → Type*} [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    (τ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (L i)) {m : ℕ} (hm : IsUnit (m : K)) :
    Nat.card (W.selmerGroup τ m) =
      Nat.card (W.toAffine.Point ⧸ (nsmulAddMonoidHom (α := W.toAffine.Point) m).range) *
        Nat.card (AddSubgroup.torsionBy (W.shafarevichTateGroup τ) m) := by
  have hker : Nat.card (W.selmerShaMap τ m).ker =
      Nat.card (W.toAffine.Point ⧸ (nsmulAddMonoidHom (α := W.toAffine.Point) m).range) := by
    rw [(W.exact_kummerSelmerMap_selmerShaMap τ hm).addMonoidHom_ker_eq]
    exact Nat.card_congr (Equiv.ofInjective _ (W.kummerSelmerMap_injective τ hm)).symm
  rw [← AddSubgroup.card_ker_mul_card_of_surjective (W.selmerShaMap_surjective τ hm), hker]

/-- **`#Sel_{deg φ}(E₁) ≤ #Sel_φ(E₁) · #Sel_φ̂(E₂)`**, from the exact sequence
`Sel_φ → Sel_{deg φ} → Sel_φ̂` of a separable isogeny. -/
theorem card_selmerGroup_degree_le {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    {ι : Type*} {L : ι → Type*} [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    (φ : Isogeny W₁.toAffine W₂.toAffine)
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField]
    (τ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (L i))
    [Finite (φ.selmerGroup τ)] [Finite (φ.dual.selmerGroup τ)] :
    Nat.card (W₁.selmerGroup τ φ.degree) ≤
      Nat.card (φ.selmerGroup τ) * Nat.card (φ.dual.selmerGroup τ) := by
  set f := φ.selmerGroupToTorsion τ
  set g := φ.selmerGroupTorsionToDual τ
  have hex := φ.exact_selmerGroupToTorsion_selmerGroupTorsionToDual τ
  rw [← AddSubgroup.card_ker_mul_card_range g, hex.addMonoidHom_ker_eq]
  refine Nat.mul_le_mul ?_ ?_
  · exact Nat.card_le_card_of_surjective _ f.rangeRestrict_surjective
  · exact Nat.card_le_card_of_injective _ Subtype.val_injective

end General

/-! ### 11a1 and 11a3 -/

/-- The embeddings of separable closures used in TauCeti's definition of `Sha`. -/
noncomputable abbrev τ₀ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion :=
  fun _ ↦ IsSepClosed.lift

/-- **`11a3(ℚ)` has exactly five points**: rank 0 (S52) and torsion `ℤ/5` (TauCeti). -/
theorem card_point_curve11a3 : Nat.card (curve11a3.baseChange ℚ).toAffine.Point = 5 := by
  have hfg : AddGroup.FG (curve11a3.baseChange ℚ).toAffine.Point :=
    WeierstrassCurve.Affine.fg_point_of_numberField (W := (curve11a3.baseChange ℚ).toAffine)
  have : Module.Finite ℤ (curve11a3.baseChange ℚ).toAffine.Point :=
    Module.Finite.iff_addGroup_fg.mpr hfg
  have htors : Module.IsTorsion ℤ (curve11a3.baseChange ℚ).toAffine.Point :=
    Module.finrank_eq_zero_iff_isTorsion.mp finrank_point_curve11a3
  have htop : AddCommGroup.torsion (curve11a3.baseChange ℚ).toAffine.Point = ⊤ := by
    rw [eq_top_iff]
    intro P _
    exact (isAddTorsion_iff_isTorsion_int.mpr htors) P
  rw [← TauCeti.WorkedExamples.card_torsion_curve11a3, htop, AddSubgroup.card_top]

theorem degree_phi11_dual : phi11.dual.degree = 5 := by
  rw [Isogeny.degree_dual, degree_phi11]

instance : Algebra.IsSeparable phi11.dual.fieldPullback.fieldRange W1.FunctionField :=
  ((phi11.isSeparable_dual_and_self_iff).2 (by rw [degree_phi11]; norm_num)).1

instance : Finite (phi11.selmerGroup τ₀) := phi11.finite_selmerGroup_place τ₀

instance : Finite (phi11.dual.selmerGroup τ₀) := phi11.dual.finite_selmerGroup_place τ₀

/-- **`#Sel₅(11a1) = 5 · #Ш(11a1)[5]`**: `11a1(ℚ) = ℤ/5`, so `E(ℚ)/5E(ℚ)` has order 5. -/
theorem card_selmerGroup_five_E11Q :
    Nat.card (E11Q.selmerGroup τ₀ 5) = 5 * Nat.card (AddSubgroup.torsionBy E11Q.sha 5) := by
  classical
  have hm : IsUnit ((5 : ℕ) : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
  rw [card_selmerGroup_eq_card_mul_card_torsionBy E11Q τ₀ hm]
  congr 1
  have hrange : (nsmulAddMonoidHom (α := E11Q.toAffine.Point) 5).range = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨P, rfl⟩
    have h5 : Nat.card E11Q.toAffine.Point • P = 0 := card_nsmul_eq_zero'
    rw [card_point_curve11a2] at h5
    exact h5
  rw [← AddSubgroup.index, hrange, AddSubgroup.index_bot]
  exact card_point_curve11a2

/-- **`Ш(11a1)[5] = 0` exactly when `#Sel₅(11a1) = 5`.** -/
theorem torsionBy_sha_five_E11Q_iff :
    AddSubgroup.torsionBy E11Q.sha 5 = ⊥ ↔ Nat.card (E11Q.selmerGroup τ₀ 5) = 5 := by
  rw [card_selmerGroup_five_E11Q, ← AddSubgroup.card_eq_one]
  omega

/-- **`#Sel₅(11a1) ≤ #Sel_φ̂(11a1) · #Sel_φ(11a3)`** for Vélu's `φ : 11a3 → 11a1`. -/
theorem card_selmerGroup_five_E11Q_le :
    Nat.card (E11Q.selmerGroup τ₀ 5) ≤
      Nat.card (phi11.dual.selmerGroup τ₀) * Nat.card (phi11.selmerGroup τ₀) := by
  have key : ∀ ψ : Isogeny W3 W1, ψ = phi11 →
      Nat.card (ψ.selmerGroup τ₀) = Nat.card (phi11.selmerGroup τ₀) := by
    rintro _ rfl
    rfl
  have : Finite (phi11.dual.dual.selmerGroup τ₀) := phi11.dual.dual.finite_selmerGroup_place τ₀
  have h := card_selmerGroup_degree_le phi11.dual τ₀
  rw [degree_phi11_dual, key _ (Isogeny.dual_dual phi11)] at h
  exact h

/-- **`Ш(11a1)[5] = 0` from the isogeny Selmer bound** `#Sel_φ̂(11a1) · #Sel_φ(11a3) ≤ 5`. -/
theorem torsionBy_sha_five_E11Q_of_card_selmerGroup
    (h : Nat.card (phi11.dual.selmerGroup τ₀) * Nat.card (phi11.selmerGroup τ₀) ≤ 5) :
    AddSubgroup.torsionBy E11Q.sha 5 = ⊥ := by
  have h5 := card_selmerGroup_five_E11Q
  have hle := card_selmerGroup_five_E11Q_le
  have : Finite (AddSubgroup.torsionBy E11Q.sha 5) := E11Q.finite_torsionBy_sha 5
  have hpos : 0 < Nat.card (AddSubgroup.torsionBy E11Q.sha 5) := Nat.card_pos
  rw [← AddSubgroup.card_eq_one]
  omega

/-- **BSD for 11a1 from the 5-isogeny Selmer bound and `Ш[p] = 0` for the primes `p ∉ {2, 5}`.**
Modularity (`EichlerShimura11`), Manin's lattice input (`ManinLattice11`), rank 0 (S52) and
`Ш[2] = 0` (`Velu11`) are theorems. -/
theorem birchSwinnertonDyer_11a1_of_selmer
    (hsel : Nat.card (phi11.dual.selmerGroup τ₀) * Nat.card (phi11.selmerGroup τ₀) ≤ 5)
    (hsha : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → AddSubgroup.torsionBy E11Q.sha p = ⊥) :
    E11Q.BirchSwinnertonDyer :=
  birchSwinnertonDyer_11a1_of_traces_odd
    (fun p _ h11 ↦ EichlerShimura.frobeniusTrace_curve11a2_eq_newform11 p h11)
    maninLattice_E11Q fun p hp h2 ↦ by
      rcases eq_or_ne p 5 with rfl | h5
      · exact torsionBy_sha_five_E11Q_of_card_selmerGroup hsel
      · exact hsha p hp h2 h5

end TauTrack.Szpiro.ShaFive
