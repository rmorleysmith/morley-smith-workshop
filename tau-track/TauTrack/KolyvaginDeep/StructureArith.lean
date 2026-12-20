/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.KolyvaginDeep.Structure
public import TauTrack.KolyvaginDeep.Main
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Descent
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Descent
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Galois
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.GaloisCohomology.Kummer
import all TauCeti.Geometry.Hodge.Decomposition
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Cyclic
import all TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus
import all TauCeti.NumberTheory.Supernatural
import all TauTrack.Kolyvagin.Conjugation
import all TauTrack.Kolyvagin.Main
import all TauTrack.Kolyvagin.RhoBar
import all TauTrack.Kolyvagin.RingClassTower
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.Kolyvagin.SelmerSystem
import all TauTrack.KolyvaginDeep.FiniteSingularDeep
import all TauTrack.KolyvaginDeep.Induction
import all TauTrack.KolyvaginDeep.Interface
import all TauTrack.KolyvaginDeep.KolyvaginPlacePow
import all TauTrack.KolyvaginDeep.Main
import all TauTrack.KolyvaginDeep.ModuleOrder
import all TauTrack.KolyvaginDeep.SelmerConjPow
import all TauTrack.KolyvaginDeep.Structure
import all TauTrack.S54.Gauss32
import TauCeti.NumberTheory.NumberField.Kummer.SelmerGroup

/-!
# Arithmetic Kolyvagin structure theorem and `Ш(E/K)[p^∞]` exponent bound

Wires `KolyvaginDeep/Structure.lean` into `KolyvaginDeep/Main.lean` to obtain the unconditional
upper-bound and equality-case halves of Kolyvagin's 1991 structure theorem (*On the structure of
Shafarevich–Tate groups*, LNM 1479, 1991) for `Ш(E/K)[p^∞]`:

## Main results

* `h1PowIncl_kummerMap`: `h1PowIncl E hMN (E.kummerMap (p ^ M) hM P) = p ^ (N - M) • E.kummerMap (p ^ N) hN P`.
* **`kolyvagin_deep_structure_over_K`** (and `_of_vanishing`): under the exact hypotheses of
  `kolyvagin_deep_over_K` (`y_K ∉ p ^ (m + 1) • E(K)`), for every `n ≥ m + 1`, there exist
  Kolyvagin's antitone divisibility invariants `m_inv : ℕ → ℕ` (`m_inv 0 ≤ m`), a stabilization
  index `R : ℕ` (`∀ r ≥ 2 * R, m_inv r = m_inv (2 * R)`), and finite `ZMod (p ^ n)`-modules
  `Qneg, Qpos` with `AddSubgroup.torsionBy (W⁄K).sha (p ^ n) ≃+ Qneg × Qpos` such that:
  1. `∀ k, invFactorExp p Qneg (2 * k) ≤ m_inv (2 * k) - m_inv (2 * k + 1)` and
     `∀ k, invFactorExp p Qpos (2 * k) ≤ m_inv (2 * k + 1) - m_inv (2 * k + 2)`;
  2. `Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p ^ n)) ∣ p ^ (2 * (m_inv 0 - m_inv (2 * R)))`;
  3. `∀ x : AddSubgroup.torsionBy (W⁄K).sha (p ^ n), p ^ (m_inv 0 - m_inv (2 * R)) • x = 0`;
  4. if `Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p ^ n)) = p ^ (2 * (m_inv 0 - m_inv (2 * R)))`,
     then `AddSubgroup.torsionBy (W⁄K).sha (p ^ n) ≃+ ∏ r : Fin (2 * R), (ZMod (p ^ (m_inv r - m_inv (r + 1))))²`.
* **`kolyvagin_deep_sha_exponent_over_K`**: for every `n : ℕ`, every element of `Ш(E/K)[p^n]` is
  killed by `p ^ m` (in particular, for `m = 1`, `Ш(E/K)[p^∞] = Ш(E/K)[p]`, unconditionally ruling
  out `ℤ/p²`).
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields TauCeti.AddCommGroup IsDedekindDomain NumberField
  TauTrack.Kolyvagin TauTrack.LocalTamagawa
open scoped AdicCompletionExtension NumberField Classical

namespace TauTrack.KolyvaginDeep

/-! ### Section 1: Level compatibility of the Kummer map -/

/-- The level inclusion `h1PowIncl : H¹(F, E[p^M]) → H¹(F, E[p^N])` maps the mod-`p^M` Kummer
class of `P ∈ E(F)` to `p ^ (N - M)` times the mod-`p^N` Kummer class of `P`. -/
theorem h1PowIncl_kummerMap {F : Type*} [Field F] [DecidableEq F] (E : WeierstrassCurve F)
    [E.IsElliptic] {p M N : ℕ} [Fact p.Prime] (hMN : M ≤ N)
    (hM : IsUnit ((p ^ M : ℕ) : F)) (hN : IsUnit ((p ^ N : ℕ) : F)) (P : E.toAffine.Point) :
    h1PowIncl (p := p) E hMN (E.kummerMap (p ^ M) hM P) =
      p ^ (N - M) • E.kummerMap (p ^ N) hN P := by
  obtain ⟨Q, hQ⟩ := exists_nsmul_eq_of_isUnit hN (E.basePointCoeff P)
  let R : E.PointCoeff := p ^ (N - M) • Q
  have hRM : p ^ M • R = E.basePointCoeff P := by
    simp only [R, ← mul_nsmul, ← pow_add, Nat.sub_add_cancel hMN, hQ]
  have hRN : p ^ N • R = E.basePointCoeff (p ^ (N - M) • P) := by
    rw [map_nsmul, ← hQ]
    simp only [R, ← mul_nsmul, mul_comm]
  rw [← map_nsmul, E.kummerMap_eq_H1pi hM hRM, E.kummerMap_eq_H1pi hN hRN,
    h1PowIncl, H1pi, QuotientAddGroup.mk'_apply]
  change QuotientAddGroup.mk _ = QuotientAddGroup.mk _
  congr 1

/-! ### Section 2: Involution eigenspace splitting and quotient helper -/

/-- Any `ZMod (p ^ M)`-module `A` (`p` odd) with an involution `τ` and `δ² = 1` splits as
`A ≃+ eigenSubmodule τ δ × eigenSubmodule τ (-δ)`. -/
private noncomputable def addEquiv_eigen_prod {p M : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {A : Type*} [AddCommGroup A] [Module (ZMod (p ^ M)) A]
    (τ : A →ₗ[ZMod (p ^ M)] A) (hτ : ∀ x, τ (τ x) = x)
    {δ : ZMod (p ^ M)} (hδ : δ * δ = 1) :
    A ≃+ eigenSubmodule τ δ × eigenSubmodule τ (-δ) := by
  let u2 : (ZMod (p ^ M))ˣ := (isUnit_two_zmod_pow (p := p) hp2 M).unit
  let half : ZMod (p ^ M) := (u2⁻¹ : (ZMod (p ^ M))ˣ)
  have h2half : (2 : ZMod (p ^ M)) * half = 1 := Units.mul_inv u2
  have hhalf_add : ∀ x : A, half • x + half • x = x := fun x ↦ by
    rw [← add_smul, ← two_mul, h2half, one_smul]
  refine
    { toFun := fun x ↦
        (⟨half • (x + δ • τ x), mem_eigenSubmodule.mpr (by
          rw [map_smul, map_add, map_smul, hτ, smul_add, smul_add, smul_add,
            smul_comm δ half x, smul_comm δ half (δ • τ x), ← mul_smul δ δ (τ x), hδ, one_smul,
            add_comm])⟩,
         ⟨half • (x - δ • τ x), mem_eigenSubmodule.mpr (by
          rw [map_smul, map_sub, map_smul, hτ, neg_smul, smul_sub, smul_sub, smul_sub,
            smul_comm δ half x, smul_comm δ half (δ • τ x), ← mul_smul δ δ (τ x), hδ, one_smul,
            neg_sub])⟩)
      invFun := fun ⟨x, y⟩ ↦ x.1 + y.1
      left_inv := fun x ↦ by
        dsimp only
        rw [smul_add, smul_sub, add_add_sub_cancel, hhalf_add]
      right_inv := fun ⟨x, y⟩ ↦ by
        have hx := mem_eigenSubmodule.mp x.2
        have hy := mem_eigenSubmodule.mp y.2
        have hδx : δ • τ x.1 = x.1 := by rw [hx, ← mul_smul, hδ, one_smul]
        have hδy : δ • τ y.1 = -y.1 := by
          rw [hy, neg_smul, smul_neg, ← mul_smul, hδ, one_smul]
        apply Prod.ext <;> apply Subtype.ext <;> dsimp only
        · rw [map_add, smul_add δ, hδx, hδy]
          have : (x.1 + y.1) + (x.1 + -y.1) = x.1 + x.1 := by abel
          rw [this, smul_add, hhalf_add]
        · rw [map_add, smul_add δ, hδx, hδy]
          have : (x.1 + y.1) - (x.1 + -y.1) = y.1 + y.1 := by abel
          rw [this, smul_add, hhalf_add]
      map_add' := fun a b ↦ by
        apply Prod.ext <;> apply Subtype.ext
        · change half • (a + b + δ • τ (a + b)) = half • (a + δ • τ a) + half • (b + δ • τ b)
          rw [map_add, smul_add δ, smul_add half, smul_add half, smul_add half, smul_add half,
            smul_add half]
          abel
        · change half • (a + b - δ • τ (a + b)) = half • (a - δ • τ a) + half • (b - δ • τ b)
          rw [map_add, smul_add δ, smul_sub half, smul_sub half, smul_sub half, smul_add half,
            smul_add half]
          abel }

/-- In `B × C`, quotienting by `H × ⊥` yields `(B ⧸ H) × C`. -/
private noncomputable def quotient_prod_left {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (H : AddSubgroup B) :
    ((B × C) ⧸ H.prod (⊥ : AddSubgroup C)) ≃+ (B ⧸ H) × C := by
  let f : B × C →+ (B ⧸ H) × C :=
    { toFun := fun ⟨b, c⟩ ↦ (QuotientAddGroup.mk b, c)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hker : f.ker = H.prod (⊥ : AddSubgroup C) := by
    ext ⟨b, c⟩
    change (QuotientAddGroup.mk b, c) = (0, 0) ↔ b ∈ H ∧ c ∈ (⊥ : AddSubgroup C)
    simp [QuotientAddGroup.eq_zero_iff]
  have hsurj : Function.Surjective f := fun ⟨qb, c⟩ ↦ by
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective qb
    exact ⟨(b, c), rfl⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj)

/-! ### Section 3: Eigenspace decomposition of `Ш(E/K)[p^n]` inside `strictEigen` -/

/-- Exact-`n` wrapper around `invFactorExp_selmer_neg_le`, avoiding unfolding `κ ∅`. -/
private theorem invFactorExp_selmer_neg_le_of_eq {p N : ℕ} [Fact p.Prime] {P : Type*}
    [DecidableEq P]
    {H : ℕ → Type*} [∀ M, AddCommGroup (H M)] [∀ M, Module (ZMod (p ^ M)) (H M)]
    {τ : ∀ M, H M →ₗ[ZMod (p ^ M)] H M}
    {Sel : ∀ M, Submodule (ZMod (p ^ M)) (H M)} [∀ M, Finite (Sel M)]
    {V : ℕ → P → Type*} [∀ M ℓ, AddCommGroup (V M ℓ)] [∀ M ℓ, Module (ZMod (p ^ M)) (V M ℓ)]
    {B : ∀ M ℓ, V M ℓ →ₗ[ZMod (p ^ M)] V M ℓ →ₗ[ZMod (p ^ M)] ZMod (p ^ M)}
    {τV : ∀ M ℓ, V M ℓ →ₗ[ZMod (p ^ M)] V M ℓ}
    {U : ∀ M ℓ, Submodule (ZMod (p ^ M)) (V M ℓ)}
    {loc : ∀ M ℓ, H M →ₗ[ZMod (p ^ M)] V M ℓ}
    {inclH : ∀ {M}, M ≤ N → H M →+ H N}
    {inclV : ∀ {M}, M ≤ N → ∀ ℓ, V M ℓ →+ V N ℓ}
    {ε : ℤ} {κ : Finset P → H N}
    (hA : KolyvaginDeepArgument p N H τ Sel V B τV U loc inclH inclV ε κ)
    {n : ℕ} (h2d : 2 * divExp p N (κ ∅) < N) (hn : N - divExp p N (κ ∅) = n) (k : ℕ) :
    invFactorExp p (KolyvaginDeepArgument.strictEigen (Sel N) (τ N) (loc N) ∅ n
      (-((ε : ℤ) : ZMod (p ^ N)))) (2 * k) ≤
      kolyvaginInv hA (2 * k) - kolyvaginInv hA (2 * k + 1) := by
  subst hn; exact invFactorExp_selmer_neg_le hA h2d k

/-- Exact-`n` wrapper around `invFactorExp_selmer_pos_le`, avoiding unfolding `κ ∅`. -/
private theorem invFactorExp_selmer_pos_le_of_eq {p N : ℕ} [Fact p.Prime] {P : Type*}
    [DecidableEq P]
    {H : ℕ → Type*} [∀ M, AddCommGroup (H M)] [∀ M, Module (ZMod (p ^ M)) (H M)]
    {τ : ∀ M, H M →ₗ[ZMod (p ^ M)] H M}
    {Sel : ∀ M, Submodule (ZMod (p ^ M)) (H M)} [∀ M, Finite (Sel M)]
    {V : ℕ → P → Type*} [∀ M ℓ, AddCommGroup (V M ℓ)] [∀ M ℓ, Module (ZMod (p ^ M)) (V M ℓ)]
    {B : ∀ M ℓ, V M ℓ →ₗ[ZMod (p ^ M)] V M ℓ →ₗ[ZMod (p ^ M)] ZMod (p ^ M)}
    {τV : ∀ M ℓ, V M ℓ →ₗ[ZMod (p ^ M)] V M ℓ}
    {U : ∀ M ℓ, Submodule (ZMod (p ^ M)) (V M ℓ)}
    {loc : ∀ M ℓ, H M →ₗ[ZMod (p ^ M)] V M ℓ}
    {inclH : ∀ {M}, M ≤ N → H M →+ H N}
    {inclV : ∀ {M}, M ≤ N → ∀ ℓ, V M ℓ →+ V N ℓ}
    {ε : ℤ} {κ : Finset P → H N}
    (hA : KolyvaginDeepArgument p N H τ Sel V B τV U loc inclH inclV ε κ)
    {n : ℕ} (h2d : 2 * divExp p N (κ ∅) < N) (hn : N - divExp p N (κ ∅) = n) (k : ℕ) :
    invFactorExp p (KolyvaginDeepArgument.strictEigen (Sel N) (τ N) (loc N) ∅ n
      ((ε : ℤ) : ZMod (p ^ N))) (2 * k + 1) ≤
      kolyvaginInv hA (2 * k + 1) - kolyvaginInv hA (2 * k + 2) := by
  subst hn; exact invFactorExp_selmer_pos_le hA h2d k

/-- Identifies the `s`-eigenspace of `selmerSpacePow W p n` under `τ` with
`KolyvaginDeepArgument.strictEigen` at depth `N ≥ n` via `h1PowIncl`. -/
private noncomputable def eigenSubmodule_equiv_strictEigen {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [Fact p.Prime] (B₁ : Set (HeightOneSpectrum (𝓞 ℚ)))
    {n N : ℕ} (hnN : n ≤ N)
    (htorsK : ∀ Q : (W⁄K).toAffine.Point, p • Q = 0 → Q = 0)
    {τ : AbsoluteGaloisGroup ℚ}
    (hτ_sel : ∀ c ∈ selmerSpacePow (K := K) W p n,
      globalConjPow σ₀ W p n τ c ∈ selmerSpacePow (K := K) W p n)
    (hsurj : ∀ y : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N)),
      y ∈ selmerSpacePow (K := K) W p N → p ^ n • y = 0 →
      ∃ c : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ n)), h1PowIncl (W⁄K) hnN c = y)
    (s : ℤ) :
    let SelM := selmerSpacePow (K := K) W p n
    let τM : SelM →ₗ[ZMod (p ^ n)] SelM :=
      { toFun := fun x ↦ ⟨globalConjPow σ₀ W p n τ x.1, hτ_sel x.1 x.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    eigenSubmodule τM ((s : ℤ) : ZMod (p ^ n)) ≃+
      KolyvaginDeepArgument.strictEigen (p := p) (N := N)
        (H := fun M ↦ H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ M)))
        (V := fun M (ℓ : KolyvaginPlacePowAway K W p N B₁) ↦ LocalH1Pow W p M ℓ.1)
        (selmerSpacePow (K := K) W p N) (globalConjPow σ₀ W p N τ)
        (fun ℓ ↦ locAtPow W p N ℓ.1) ∅ n ((s : ℤ) : ZMod (p ^ N)) := by
  intro SelM τM
  have hincl_eig : ∀ x : SelM,
      τM x = ((s : ZMod (p ^ n))) • x ↔
        globalConjPow σ₀ W p N τ (h1PowIncl (W⁄K) hnN x.1) =
          ((s : ZMod (p ^ N))) • h1PowIncl (W⁄K) hnN x.1 := fun x ↦ by
    have hcomm : globalConjPow σ₀ W p N τ (h1PowIncl (W⁄K) hnN x.1) =
        h1PowIncl (W⁄K) hnN (τM x).1 := galoisConj_h1PowIncl σ₀ W hnN τ x.1
    rw [hcomm, Int.cast_smul_eq_zsmul (ZMod (p ^ N)), ← map_zsmul]
    constructor
    · intro h
      have h' : (τM x).1 = s • x.1 := by
        simpa [Int.cast_smul_eq_zsmul (ZMod (p ^ n))] using congrArg Subtype.val h
      rw [h']
    · intro h
      apply Subtype.ext
      have h' := h1PowIncl_injective_of_torsion_eq_zero (W⁄K) hnN htorsK h
      simpa [Int.cast_smul_eq_zsmul (ZMod (p ^ n))] using h'
  let S := KolyvaginDeepArgument.strictEigen (p := p) (N := N)
    (H := fun M ↦ H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ M)))
    (V := fun M (ℓ : KolyvaginPlacePowAway K W p N B₁) ↦ LocalH1Pow W p M ℓ.1)
    (selmerSpacePow (K := K) W p N) (globalConjPow σ₀ W p N τ)
    (fun ℓ ↦ locAtPow W p N ℓ.1) ∅ n ((s : ℤ) : ZMod (p ^ N))
  let f : eigenSubmodule τM ((s : ℤ) : ZMod (p ^ n)) →+ S :=
    { toFun := fun x ↦ ⟨h1PowIncl (W⁄K) hnN x.1.1,
        (h1PowIncl_mem_selmerSpacePow_iff hnN x.1.1).mp x.1.2,
        by rw [← map_nsmul, pow_nsmul_eq_zero_of_zmodModule (p := p) (N := n) x.1.1, map_zero],
        (hincl_eig x.1).mp (mem_eigenSubmodule.mp x.2),
        fun _ hq ↦ absurd hq (Finset.notMem_empty _)⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (Subtype.ext
      (h1PowIncl_injective_of_torsion_eq_zero (W⁄K) hnN htorsK (congrArg Subtype.val h)))
  have hf_surj : Function.Surjective f := fun y ↦ by
    obtain ⟨c, hc⟩ := hsurj y.1 y.2.1 y.2.2.1
    have hcSel : c ∈ SelM := (h1PowIncl_mem_selmerSpacePow_iff hnN c).mpr (hc.symm ▸ y.2.1)
    have hcτ : τM ⟨c, hcSel⟩ = ((s : ℤ) : ZMod (p ^ n)) • ⟨c, hcSel⟩ :=
      (hincl_eig ⟨c, hcSel⟩).mpr (by rw [hc]; exact y.2.2.2.1)
    exact ⟨⟨⟨c, hcSel⟩, mem_eigenSubmodule.mpr hcτ⟩, Subtype.ext hc⟩
  exact AddEquiv.ofBijective f ⟨hf_inj, hf_surj⟩

/-- Cardinality of the image of `kummerSelmerMap` when `rank E(K) = 1` and `E(K)[p] = 0`. -/
private theorem natCard_range_kummerSelmerMap_eq_pow {K : Type} [Field K] [NumberField K]
    [DecidableEq K] (W : WeierstrassCurve ℚ) [W.IsElliptic] {p n : ℕ} [hp : Fact p.Prime]
    (hmn : IsUnit ((p ^ n : ℕ) : K))
    (htorsK : ∀ Q : (W⁄K).toAffine.Point, p • Q = 0 → Q = 0)
    (hrK : Module.finrank ℤ (W⁄K).toAffine.Point = 1) :
    Nat.card ((W⁄K).kummerSelmerMap (placeEmb (K := K)) hmn).range = p ^ n := by
  have hinj := (W⁄K).kummerSelmerMap_injective (placeEmb (K := K)) hmn
  have h1 : Nat.card ((W⁄K).kummerSelmerMap (placeEmb (K := K)) hmn).range =
      Nat.card ((W⁄K).toAffine.Point ⧸
        (nsmulAddMonoidHom (α := (W⁄K).toAffine.Point) (p ^ n)).range) :=
    Nat.card_congr (Equiv.ofInjective _ hinj).symm
  have : AddGroup.FG (W⁄K).toAffine.Point :=
    WeierstrassCurve.Affine.fg_point_of_numberField (W := (W⁄K).toAffine)
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have hidx := AddSubgroup.index_range_nsmul_of_fg (W⁄K).toAffine.Point (p ^ n)
  have hker : (nsmulAddMonoidHom (α := (W⁄K).toAffine.Point) (p ^ n)).ker = ⊥ := by
    rw [AddSubgroup.eq_bot_iff_forall]
    intro Q hQ
    exact nsmul_pow_eq_zero_of_nsmul_eq_zero htorsK n Q (AddMonoidHom.mem_ker.mp hQ)
  rw [hker, AddSubgroup.card_bot, mul_one, hrK, pow_one] at hidx
  exact h1.trans hidx

/-- If `divExp p (n + d₀) (kummerMap (p^(n + d₀)) yK) = d₀` and `E(K)[p] = 0`, then `yK = p^d₀ • P₀`
for some `P₀ ∈ E(K)`. -/
private theorem exists_pow_nsmul_eq_of_divExp {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (W : WeierstrassCurve ℚ) [W.IsElliptic] {p n d₀ N : ℕ} [Fact p.Prime] (hN_eq : N = n + d₀)
    (htorsK : ∀ Q : (W⁄K).toAffine.Point, p • Q = 0 → Q = 0)
    (hmN : IsUnit ((p ^ N : ℕ) : K)) {yK : (W⁄K).toAffine.Point}
    (hdiv_κ0 : divExp p N ((W⁄K).kummerMap (p ^ N) hmN yK) = d₀) :
    ∃ P₀ : (W⁄K).toAffine.Point, p ^ d₀ • P₀ = yK := by
  have hpow := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) ((W⁄K).kummerMap (p ^ N) hmN yK)
  have hord_eq : ordExp p ((W⁄K).kummerMap (p ^ N) hmN yK) = n := by
    have := ordExp_add_divExp hpow; omega
  have hkill : (W⁄K).kummerMap (p ^ N) hmN (p ^ n • yK) = 0 := by
    rw [map_nsmul, ← hord_eq]
    exact pow_ordExp_nsmul_eq_zero hpow
  obtain ⟨Q, hQ⟩ := (WeierstrassCurve.kummerMap_eq_zero_iff hmN).mp hkill
  refine ⟨Q, ?_⟩
  have hsub : p ^ n • (p ^ d₀ • Q - yK) = 0 := by
    rw [smul_sub, ← mul_nsmul, ← pow_add, show d₀ + n = N by omega, hQ, sub_self]
  exact sub_eq_zero.mp (nsmul_pow_eq_zero_of_nsmul_eq_zero htorsK n _ hsub)

/-- Level-`n` decomposition of `Ш(E/K)[p^n]` into `(Sel_{p^n})^{-ε} × ((Sel_{p^n})^{+ε} ⧸ ⟨z₀⟩)`
when `rank E(K) = 1`, `E(K)[p] = 0`, and `z₀ = κ_n(P₀)` has exact order `p^n` in the `+ε`
eigenspace. -/
private theorem sha_equiv_eigen_quot {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (W : WeierstrassCurve ℚ) [W.IsElliptic] {p n : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hmn : IsUnit ((p ^ n : ℕ) : K))
    (htorsK : ∀ Q : (W⁄K).toAffine.Point, p • Q = 0 → Q = 0)
    (hrK : Module.finrank ℤ (W⁄K).toAffine.Point = 1)
    (τM : selmerSpacePow (K := K) W p n →ₗ[ZMod (p ^ n)] selmerSpacePow (K := K) W p n)
    (hτM : ∀ x, τM (τM x) = x) {δM : ZMod (p ^ n)} (hδM : δM * δM = 1)
    (P₀ : (W⁄K).toAffine.Point) (z₀ : eigenSubmodule τM δM)
    (hz₀_val : z₀.1.1 = (W⁄K).kummerMap (p ^ n) hmn P₀) (hz₀_ord : ordExp p z₀ = n) :
    Nonempty (AddSubgroup.torsionBy (W⁄K).sha (p ^ n) ≃+
      eigenSubmodule τM (-δM) × ((eigenSubmodule τM δM) ⧸ AddSubgroup.zmultiples z₀)) := by
  let SelM := selmerSpacePow (K := K) W p n
  let Qpos := (eigenSubmodule τM δM) ⧸ AddSubgroup.zmultiples z₀
  let Qneg := eigenSubmodule τM (-δM)
  let eSplitM : SelM ≃+ eigenSubmodule τM δM × Qneg := addEquiv_eigen_prod hp2 τM hτM hδM
  let eSel : (W⁄K).selmerGroup (placeEmb (K := K)) (p ^ n) ≃+ SelM :=
    { toFun := fun x ↦ ⟨x.1, (AddSubgroup.mem_toZModSubmodule (p ^ n)).mpr x.2⟩
      invFun := fun x ↦ ⟨x.1, (AddSubgroup.mem_toZModSubmodule (p ^ n)).mp x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let Krange : AddSubgroup ((W⁄K).selmerGroup (placeEmb (K := K)) (p ^ n)) :=
    ((W⁄K).kummerSelmerMap (placeEmb (K := K)) hmn).range
  let Zrange : AddSubgroup ((W⁄K).selmerGroup (placeEmb (K := K)) (p ^ n)) :=
    ((AddSubgroup.zmultiples z₀).prod (⊥ : AddSubgroup Qneg)).comap
      (eSplitM.toAddMonoidHom.comp eSel.toAddMonoidHom)
  have hZ_le_K : Zrange ≤ Krange := by
    intro x hx
    change eSplitM (eSel x) ∈ (AddSubgroup.zmultiples z₀).prod (⊥ : AddSubgroup Qneg) at hx
    rcases hx with ⟨hx1, hx2⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx1
    have hx_eq : eSel x = (k • z₀).1 := by
      have hpair : eSplitM (eSel x) = (k • z₀, 0) := Prod.ext hk.symm hx2
      have := congrArg eSplitM.symm hpair
      rw [AddEquiv.symm_apply_apply] at this
      simpa [eSplitM, addEquiv_eigen_prod] using this
    refine ⟨QuotientAddGroup.mk (k • P₀), ?_⟩
    apply Subtype.ext
    have hval : (eSel x).1 = k • (W⁄K).kummerMap (p ^ n) hmn P₀ := by
      rw [← hz₀_val]
      exact congrArg Subtype.val hx_eq
    change (W⁄K).kummerClassMap (p ^ n) hmn (QuotientAddGroup.mk (k • P₀)) = x.1
    rw [WeierstrassCurve.kummerClassMap_mk, map_zsmul]
    exact hval.symm
  have hcard_Z : Nat.card Zrange = p ^ n := by
    let eZ : Zrange ≃ AddSubgroup.zmultiples z₀ :=
      { toFun := fun x ↦ ⟨(eSplitM (eSel x.1)).1, x.2.1⟩
        invFun := fun y ↦ ⟨eSel.symm (eSplitM.symm (y.1, 0)),
          AddSubgroup.mem_comap.mpr (by
            simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
              AddEquiv.apply_symm_apply]
            exact ⟨y.2, rfl⟩)⟩
        left_inv := fun x ↦ by
          apply Subtype.ext
          apply eSel.injective; apply eSplitM.injective
          simp only [AddEquiv.apply_symm_apply]
          exact Prod.ext rfl x.2.2.symm
        right_inv := fun y ↦ by
          apply Subtype.ext
          simp only [AddEquiv.apply_symm_apply] }
    rw [Nat.card_congr eZ, Nat.card_zmultiples,
      addOrderOf_eq_pow_ordExp (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := n) z₀), hz₀_ord]
  have hcard_K : Nat.card Krange = p ^ n :=
    natCard_range_kummerSelmerMap_eq_pow W hmn htorsK hrK
  have hZ_eq_K : Zrange = Krange := by
    have : Finite Krange :=
      Nat.finite_of_card_ne_zero (by rw [hcard_K]; exact pow_ne_zero n hp.out.ne_zero)
    exact AddSubgroup.eq_of_le_of_card_ge hZ_le_K (by rw [hcard_Z, hcard_K])
  have hker_sha : ((W⁄K).selmerShaMap (placeEmb (K := K)) (p ^ n)).ker = Krange :=
    ((W⁄K).exact_kummerSelmerMap_selmerShaMap (placeEmb (K := K)) hmn).addMonoidHom_ker_eq
  have hsha_eq : (W⁄K).sha = (W⁄K).shafarevichTateGroup (placeEmb (K := K)) :=
    (W⁄K).sha_eq_shafarevichTateGroup (placeEmb (K := K))
  let eSha1 : AddSubgroup.torsionBy (W⁄K).sha (p ^ n) ≃+
      AddSubgroup.torsionBy ((W⁄K).shafarevichTateGroup (placeEmb (K := K))) (p ^ n) :=
    AddEquiv.cast (M := fun G : AddSubgroup _ ↦ AddSubgroup.torsionBy G (p ^ n)) hsha_eq
  let eQuot1 : ((W⁄K).selmerGroup (placeEmb (K := K)) (p ^ n) ⧸ Krange) ≃+
      AddSubgroup.torsionBy ((W⁄K).shafarevichTateGroup (placeEmb (K := K))) (p ^ n) :=
    (QuotientAddGroup.quotientAddEquivOfEq hker_sha.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _
        ((W⁄K).selmerShaMap_surjective (placeEmb (K := K)) hmn))
  let eQuot2 : ((W⁄K).selmerGroup (placeEmb (K := K)) (p ^ n) ⧸ Zrange) ≃+ Qpos × Qneg :=
    (QuotientAddGroup.congr Zrange ((AddSubgroup.zmultiples z₀).prod (⊥ : AddSubgroup Qneg))
      (eSel.trans eSplitM) (by
        ext ⟨a, b⟩
        simp only [Zrange, AddSubgroup.mem_map, AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom,
          AddMonoidHom.comp_apply]
        constructor
        · rintro ⟨x, hx, hxe⟩; rwa [← hxe]
        · intro hab
          refine ⟨eSel.symm (eSplitM.symm (a, b)), ?_, ?_⟩ <;>
            simp [AddEquiv.apply_symm_apply, hab])).trans
      (quotient_prod_left (AddSubgroup.zmultiples z₀))
  exact ⟨eSha1.trans (eQuot1.symm.trans ((QuotientAddGroup.quotientAddEquivOfEq hZ_eq_K.symm).trans
    (eQuot2.trans (AddEquiv.prodComm (M := Qpos) (N := Qneg)))))⟩

/-- Decomposes `Ш(E/K)[p^n]` into finite `ZMod (p ^ n)`-modules `Qneg × Qpos` embedded in the
minus and plus strict eigenspaces at depth `N = n + d₀`, splitting off the cyclic Kummer image
`ZMod (p ^ n) · κ(P₀)` from the `+ε` eigenspace. -/
private theorem sha_eigen_decomp_pow {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (B₁ : Set (HeightOneSpectrum (𝓞 ℚ)))
    {ε : ℤ} (hε : ε * ε = 1) {yK : (W⁄K).toAffine.Point}
    {n d₀ N : ℕ} (hN_eq : N = n + d₀) (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (htorsK : ∀ Q : (W⁄K).toAffine.Point, p • Q = 0 → Q = 0)
    (hrK : Module.finrank ℤ (W⁄K).toAffine.Point = 1)
    {τ : AbsoluteGaloisGroup ℚ}
    (hτ_sel : ∀ c ∈ selmerSpacePow (K := K) W p n,
      globalConjPow σ₀ W p n τ c ∈ selmerSpacePow (K := K) W p n)
    (hτ_inv : ∀ c : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ n)),
      globalConjPow σ₀ W p n τ (globalConjPow σ₀ W p n τ c) = c)
    (hsurj : ∀ y : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ N)),
      y ∈ selmerSpacePow (K := K) W p N → p ^ n • y = 0 →
      ∃ c : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ n)), h1PowIncl (W⁄K) hnN c = y)
    (hmN : IsUnit ((p ^ N : ℕ) : K))
    (hdiv_κ0 : divExp p N ((W⁄K).kummerMap (p ^ N) hmN yK) = d₀)
    (hκ_eig : globalConjPow σ₀ W p N τ ((W⁄K).kummerMap (p ^ N) hmN yK) =
      ((ε : ℤ) : ZMod (p ^ N)) • (W⁄K).kummerMap (p ^ N) hmN yK) :
    ∃ (Qneg Qpos : Type)
      (_ : AddCommGroup Qneg) (_ : Module (ZMod (p ^ n)) Qneg) (_ : Finite Qneg)
      (_ : AddCommGroup Qpos) (_ : Module (ZMod (p ^ n)) Qpos) (_ : Finite Qpos),
      Nonempty (AddSubgroup.torsionBy (W⁄K).sha (p ^ n) ≃+ Qneg × Qpos) ∧
      Nonempty (Qneg ≃+ KolyvaginDeepArgument.strictEigen (p := p) (N := N)
        (H := fun M ↦ H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ M)))
        (V := fun M (ℓ : KolyvaginPlacePowAway K W p N B₁) ↦ LocalH1Pow W p M ℓ.1)
        (selmerSpacePow (K := K) W p N) (globalConjPow σ₀ W p N τ)
        (fun ℓ ↦ locAtPow W p N ℓ.1) ∅ n (-((ε : ℤ) : ZMod (p ^ N)))) ∧
      Nonempty (ZMod (p ^ n) × Qpos ≃+ KolyvaginDeepArgument.strictEigen (p := p) (N := N)
        (H := fun M ↦ H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ M)))
        (V := fun M (ℓ : KolyvaginPlacePowAway K W p N B₁) ↦ LocalH1Pow W p M ℓ.1)
        (selmerSpacePow (K := K) W p N) (globalConjPow σ₀ W p N τ)
        (fun ℓ ↦ locAtPow W p N ℓ.1) ∅ n ((ε : ℤ) : ZMod (p ^ N))) := by
  have hmn : IsUnit ((p ^ n : ℕ) : K) :=
    (Nat.cast_ne_zero.mpr (pow_ne_zero n hp.out.ne_zero)).isUnit
  obtain ⟨P₀, hP₀⟩ := exists_pow_nsmul_eq_of_divExp W hN_eq htorsK hmN hdiv_κ0
  have hincl_P0 : h1PowIncl (W⁄K) hnN ((W⁄K).kummerMap (p ^ n) hmn P₀) =
      (W⁄K).kummerMap (p ^ N) hmN yK := by
    rw [h1PowIncl_kummerMap (W⁄K) hnN hmn hmN P₀, ← map_nsmul, show N - n = d₀ by omega, hP₀]
  let SelM := selmerSpacePow (K := K) W p n
  let τM : SelM →ₗ[ZMod (p ^ n)] SelM :=
    { toFun := fun x ↦ ⟨globalConjPow σ₀ W p n τ x.1, hτ_sel x.1 x.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  have hτM : ∀ x : SelM, τM (τM x) = x := fun x ↦ Subtype.ext (hτ_inv x.1)
  set δM : ZMod (p ^ n) := ((ε : ℤ) : ZMod (p ^ n))
  have hδM : δM * δM = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hε; simpa [δM] using this
  let ePos := eigenSubmodule_equiv_strictEigen σ₀ W B₁ hnN htorsK hτ_sel hsurj ε
  let eNegRaw := eigenSubmodule_equiv_strictEigen σ₀ W B₁ hnN htorsK hτ_sel hsurj (-ε)
  let eNegCast1 : eigenSubmodule τM (-δM) ≃+ eigenSubmodule τM (((-ε : ℤ) : ZMod (p ^ n))) :=
    { toFun := fun x ↦ ⟨x.1, mem_eigenSubmodule.mpr (by simpa [δM] using mem_eigenSubmodule.mp x.2)⟩
      invFun := fun x ↦ ⟨x.1, mem_eigenSubmodule.mpr (by simpa [δM] using mem_eigenSubmodule.mp x.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let eNegCast2 :
      KolyvaginDeepArgument.strictEigen (p := p) (N := N)
        (H := fun M ↦ H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ M)))
        (V := fun M (ℓ : KolyvaginPlacePowAway K W p N B₁) ↦ LocalH1Pow W p M ℓ.1)
        (selmerSpacePow (K := K) W p N) (globalConjPow σ₀ W p N τ)
        (fun ℓ ↦ locAtPow W p N ℓ.1) ∅ n (((-ε : ℤ) : ZMod (p ^ N))) ≃+
      KolyvaginDeepArgument.strictEigen (p := p) (N := N)
        (H := fun M ↦ H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ M)))
        (V := fun M (ℓ : KolyvaginPlacePowAway K W p N B₁) ↦ LocalH1Pow W p M ℓ.1)
        (selmerSpacePow (K := K) W p N) (globalConjPow σ₀ W p N τ)
        (fun ℓ ↦ locAtPow W p N ℓ.1) ∅ n (-((ε : ℤ) : ZMod (p ^ N))) :=
    { toFun := fun x ↦ ⟨x.1, x.2.1, x.2.2.1, by simpa using x.2.2.2.1, x.2.2.2.2⟩
      invFun := fun x ↦ ⟨x.1, x.2.1, x.2.2.1, by simpa using x.2.2.2.1, x.2.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let eNeg := (eNegCast1.trans eNegRaw).trans eNegCast2
  let z₀M : SelM := ⟨(W⁄K).kummerMap (p ^ n) hmn P₀,
    (AddSubgroup.mem_toZModSubmodule (p ^ n)).mpr
      ((W⁄K).kummerMap_mem_selmerGroup (placeEmb (K := K)) hmn P₀)⟩
  have hz₀_eig : τM z₀M = δM • z₀M := by
    apply Subtype.ext
    have h1 : h1PowIncl (W⁄K) hnN (τM z₀M).1 = h1PowIncl (W⁄K) hnN (ε • z₀M.1) := by
      change h1PowIncl (W⁄K) hnN (galoisConj ℚ K σ₀ W (p ^ n) τ z₀M.1) = _
      rw [← galoisConj_h1PowIncl σ₀ W hnN τ z₀M.1, map_zsmul]
      change globalConjPow σ₀ W p N τ (h1PowIncl (W⁄K) hnN ((W⁄K).kummerMap (p ^ n) hmn P₀)) = _
      rw [hincl_P0, hκ_eig, Int.cast_smul_eq_zsmul (ZMod (p ^ N))]
    have h2 := h1PowIncl_injective_of_torsion_eq_zero (W⁄K) hnN htorsK h1
    simpa [δM, Int.cast_smul_eq_zsmul (ZMod (p ^ n))] using h2
  let z₀ : eigenSubmodule τM δM := ⟨z₀M, mem_eigenSubmodule.mpr hz₀_eig⟩
  have hz₀_ord : ordExp p z₀ = n := by
    have hκ_N := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) ((W⁄K).kummerMap (p ^ N) hmN yK)
    have hκ_ord : ordExp p ((W⁄K).kummerMap (p ^ N) hmN yK) = n := by
      have := ordExp_add_divExp hκ_N; omega
    have h2 : ordExp p z₀ = ordExp p ((W⁄K).kummerMap (p ^ N) hmN yK) := by
      have hinc_z : h1PowIncl (W⁄K) hnN z₀.1.1 = (W⁄K).kummerMap (p ^ N) hmN yK := hincl_P0
      rw [← hinc_z]
      exact (ordExp_map_eq_of_injective (p := p) (N := n)
        (f := (h1PowIncl (W⁄K) hnN).comp
          (SelM.subtype.toAddMonoidHom.comp (eigenSubmodule τM δM).subtype.toAddMonoidHom))
        (fun a b hab ↦ Subtype.ext (Subtype.ext
          (h1PowIncl_injective_of_torsion_eq_zero (W⁄K) hnN htorsK hab)))
        (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := n) z₀)).symm
    exact h2.trans hκ_ord
  let Qpos := (eigenSubmodule τM δM) ⧸ AddSubgroup.zmultiples z₀
  let Qneg := eigenSubmodule τM (-δM)
  let Hsub : Submodule (ZMod (p ^ n)) (eigenSubmodule τM δM) :=
    Submodule.span (ZMod (p ^ n)) {z₀}
  have hHsub_eq : Hsub.toAddSubgroup = AddSubgroup.zmultiples z₀ := by
    ext x
    simp only [Hsub, Submodule.mem_toAddSubgroup, Submodule.mem_span_singleton,
      AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨(c.val : ℤ), ?_⟩
      rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ n)), ZMod.natCast_zmod_val]
    · rintro ⟨k, rfl⟩
      exact ⟨(k : ZMod (p ^ n)), Int.cast_smul_eq_zsmul (ZMod (p ^ n)) k z₀⟩
  let QposMod := (eigenSubmodule τM δM) ⧸ Hsub
  let eQpos : Qpos ≃+ QposMod := QuotientAddGroup.quotientAddEquivOfEq hHsub_eq.symm
  have : Finite Qpos := Quotient.finite _
  have : Finite QposMod := Finite.of_equiv Qpos eQpos.toEquiv
  have : Finite Qneg := inferInstance
  obtain ⟨eSplitPos⟩ := exists_addEquiv_zmod_prod_quotient (p := p) hn1 z₀ hz₀_ord
  obtain ⟨eSha0⟩ := sha_equiv_eigen_quot W hp2 hmn htorsK hrK τM hτM hδM P₀ z₀ rfl hz₀_ord
  let eSha : AddSubgroup.torsionBy (W⁄K).sha (p ^ n) ≃+ Qneg × QposMod :=
    eSha0.trans ((AddEquiv.refl Qneg).prodCongr eQpos)
  let ePosFull :=
    (((AddEquiv.refl (ZMod (p ^ n))).prodCongr eQpos.symm).trans eSplitPos.symm).trans ePos
  exact ⟨Qneg, QposMod, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ⟨eSha⟩, ⟨eNeg⟩, ⟨ePosFull⟩⟩

/-! ### Section 4: Kolyvagin's Structure Theorem over `K` and `p ^ m` exponent bound -/

/-- **Kolyvagin's Structure Theorem (upper-bound and equality-case halves) over `K`**.

Under the exact hypotheses of `kolyvagin_deep_over_K_of_vanishing`, for every `n ≥ m + 1`,
Kolyvagin's antitone divisibility invariants `m_inv : ℕ → ℕ` (`m_inv 0 ≤ m`, stabilizing at `2 * R`)
bound every even-indexed invariant factor of `Ш(E/K)[p^n]⁻` and `Ш(E/K)[p^n]⁺`, sharpen the order
bound to `p ^ (2 * (m_inv 0 - m_inv (2 * R)))`, bound the exponent by `p ^ (m_inv 0 - m_inv (2 * R))`,
and force the exact paired-square isomorphism whenever the order bound is met. -/
theorem kolyvagin_deep_structure_over_K_of_vanishing {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), ∀ N : ℕ, DescentClassesVanishAt W (p ^ N) w)
    (h2 : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} (hε : ε * ε = 1) {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood ε yK)
    {m : ℕ} (h5 : ∀ Q : (W⁄K).toAffine.Point, p ^ (m + 1) • Q ≠ yK)
    {n : ℕ} (hn : m + 1 ≤ n) :
    ∃ (m_inv : ℕ → ℕ) (R : ℕ) (Qneg Qpos : Type)
      (_ : AddCommGroup Qneg) (_ : Module (ZMod (p ^ n)) Qneg) (_ : Finite Qneg)
      (_ : AddCommGroup Qpos) (_ : Module (ZMod (p ^ n)) Qpos) (_ : Finite Qpos),
      (m_inv 0 ≤ m) ∧
      (∀ r, m_inv (r + 1) ≤ m_inv r) ∧
      (∀ r, 2 * R ≤ r → m_inv r = m_inv (2 * R)) ∧
      Nonempty (AddSubgroup.torsionBy (W⁄K).sha (p ^ n) ≃+ Qneg × Qpos) ∧
      (∀ k, invFactorExp p Qneg (2 * k) ≤ m_inv (2 * k) - m_inv (2 * k + 1)) ∧
      (∀ k, invFactorExp p Qpos (2 * k) ≤ m_inv (2 * k + 1) - m_inv (2 * k + 2)) ∧
      (Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p ^ n)) ∣ p ^ (2 * (m_inv 0 - m_inv (2 * R)))) ∧
      (∀ x : AddSubgroup.torsionBy (W⁄K).sha (p ^ n), p ^ (m_inv 0 - m_inv (2 * R)) • x = 0) ∧
      (Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p ^ n)) = p ^ (2 * (m_inv 0 - m_inv (2 * R))) →
        Nonempty (AddSubgroup.torsionBy (W⁄K).sha (p ^ n) ≃+
          ((r : Fin (2 * R)) → ZMod (p ^ (m_inv r - m_inv (r + 1))) ×
            ZMod (p ^ (m_inv r - m_inv (r + 1)))))) := by
  have htorsK : ∀ Q : (W⁄K).toAffine.Point, p • Q = 0 → Q = 0 :=
    torsion_over_K_eq_zero hK hp2 h2
  have ⟨hrK, _, _⟩ :=
    kolyvagin_deep_over_K_of_vanishing hK hdiscr σ₀ W hp2 hloc h2 hB₁ hε pts h5
  have hm1 : IsUnit ((p ^ (m + 1) : ℕ) : K) :=
    (Nat.cast_ne_zero.mpr (pow_ne_zero (m + 1) hp.out.ne_zero)).isUnit
  set d₀ := divExp p (m + 1) ((W⁄K).kummerMap (p ^ (m + 1)) hm1 yK)
  set N := n + d₀
  have hN_ge : m + 1 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hn1 : 1 ≤ n := by omega
  have ⟨hdN, hd0_le⟩ := divExp_kummerMap_eq_const (W⁄K) htorsK h5 hN_ge
  have h2d : 2 * d₀ < N := by omega
  obtain ⟨τ, -, hτ, hτ2, hτne⟩ := exists_complexConj_pow_of_isTotallyComplex σ₀ W p hp2 N
  have hArg := kolyvaginDeepArgument_of_ringClass hK hdiscr σ₀ W hp2 hN1 (fun w ↦ hloc w N)
    h2 hB₁ hε pts hτ hτ2 hτne
  let H := deepHeegnerSystem hK hdiscr hp2 hN1 pts
  have hpK : IsUnit (p : K) := (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
  have hmN : IsUnit ((p ^ N : ℕ) : K) :=
    (Nat.cast_ne_zero.mpr (pow_ne_zero N hp.out.ne_zero)).isUnit
  let hAN : ∀ (t : Finset (KolyvaginPlacePowAway K W p N B₁)),
      ∀ a : ((W⁄K)⁄(ringClassFieldOf K
        (kolyvaginConductor (t.map (kolyvaginPlacePowAwayEmb hN1))))).toAffine.Point,
        p ^ N • a = 0 → a = 0 :=
    fun t a ha ↦ nsmul_pow_eq_zero_of_nsmul_eq_zero
      (torsion_eq_zero_of_isAbelianGalois hp2 hK h2 hpK
        (ringClassFieldOf K (kolyvaginConductor (t.map (kolyvaginPlacePowAwayEmb hN1))))) N a ha
  have hκ0 : H.kappa hAN hmN ∅ = (W⁄K).kummerMap (p ^ N) hmN yK :=
    H.kappa_empty_eq_kummerMap hAN hmN (deepHeegnerSystem_basePointCoeff_yK hK hdiscr hp2 hN1 pts)
  have hdiv_κ0 : divExp p N (H.kappa hAN hmN ∅) = d₀ := by rw [hκ0]; exact hdN
  have hNsub : N - d₀ = n := by omega
  have hκ_eig : globalConjPow σ₀ W p N τ ((W⁄K).kummerMap (p ^ N) hmN yK) =
      ((ε : ℤ) : ZMod (p ^ N)) • (W⁄K).kummerMap (p ^ N) hmN yK := by
    rw [← hκ0]
    simpa [KolyvaginDeepArgument.signInt] using hArg.κ_eigen ∅
  let m_inv : ℕ → ℕ := kolyvaginInv hArg
  have hm0 : m_inv 0 = d₀ := (kolyvaginInv_zero hArg).trans hdiv_κ0
  have hm_anti : ∀ r, m_inv (r + 1) ≤ m_inv r := kolyvaginInv_antitone hArg
  obtain ⟨R, hR_lim⟩ := exists_kolyvaginInv_eq_lim hArg
  have hR_stab : ∀ r, 2 * R ≤ r → m_inv r = m_inv (2 * R) := fun r hr ↦
    (hR_lim r hr).trans (hR_lim (2 * R) le_rfl).symm
  obtain ⟨Qneg, QposMod, _, _, _, _, _, _, ⟨eSha⟩, ⟨eNeg⟩, ⟨ePosFull⟩⟩ :=
    sha_eigen_decomp_pow σ₀ W hp2 B₁ hε (n := n) (d₀ := d₀) (N := N) rfl hn1 (by omega : n ≤ N)
      htorsK hrK (hArg.sel_τ n) (hArg.involutive n) (hArg.inclH_surj_Sel (by omega : n ≤ N))
      hmN hdN hκ_eig
  have hQneg_bd : ∀ k, invFactorExp p Qneg (2 * k) ≤ m_inv (2 * k) - m_inv (2 * k + 1) := fun k ↦ by
    have : Finite (KolyvaginDeepArgument.strictEigen (p := p) (N := N)
        (H := fun M ↦ H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ M)))
        (V := fun M (ℓ : KolyvaginPlacePowAway K W p N B₁) ↦ LocalH1Pow W p M ℓ.1)
        (selmerSpacePow (K := K) W p N) (globalConjPow σ₀ W p N τ)
        (fun ℓ ↦ locAtPow W p N ℓ.1) ∅ n (-((ε : ℤ) : ZMod (p ^ N)))) :=
      Finite.of_equiv Qneg eNeg.toEquiv
    rw [invFactorExp_congr eNeg]
    exact invFactorExp_selmer_neg_le_of_eq hArg (by rw [hdiv_κ0]; exact h2d)
      (by rw [hdiv_κ0, hNsub]) k
  have hQpos_bd : ∀ k, invFactorExp p QposMod (2 * k) ≤ m_inv (2 * k + 1) - m_inv (2 * k + 2) :=
    fun k ↦ by
      have : Finite (KolyvaginDeepArgument.strictEigen (p := p) (N := N)
          (H := fun M ↦ H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ M)))
          (V := fun M (ℓ : KolyvaginPlacePowAway K W p N B₁) ↦ LocalH1Pow W p M ℓ.1)
          (selmerSpacePow (K := K) W p N) (globalConjPow σ₀ W p N τ)
          (fun ℓ ↦ locAtPow W p N ℓ.1) ∅ n ((ε : ℤ) : ZMod (p ^ N))) :=
        Finite.of_equiv (ZMod (p ^ n) × QposMod) ePosFull.toEquiv
      rw [← invFactorExp_zmod_pow_prod_succ (p := p) hn1
          (fun x : QposMod ↦ pow_nsmul_eq_zero_of_zmodModule (p := p) (N := n) x),
        invFactorExp_congr ePosFull]
      exact invFactorExp_selmer_pos_le_of_eq hArg (by rw [hdiv_κ0]; exact h2d)
        (by rw [hdiv_κ0, hNsub]) k
  have ⟨hlen_bd, hexp_bd, hstruct⟩ :=
    lenExp_add_le_and_structure_of_invFactorExp_le (p := p) (N := n) m_inv hm_anti R hR_stab
      hQneg_bd hQpos_bd
  have hcard_sha : Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p ^ n)) =
      p ^ (lenExp p Qneg + lenExp p QposMod) := by
    rw [Nat.card_congr eSha.toEquiv, Nat.card_prod,
      natCard_eq_pow_lenExp_zmod (p := p) (N := n) Qneg,
      natCard_eq_pow_lenExp_zmod (p := p) (N := n) QposMod, pow_add]
  have hm_le_anti : ∀ {a b : ℕ}, a ≤ b → m_inv b ≤ m_inv a := fun {a b} hab ↦ by
    induction hab with
    | refl => exact le_rfl
    | @step b' _ ih => exact (hm_anti b').trans ih
  have hexp_all : ∀ x : AddSubgroup.torsionBy (W⁄K).sha (p ^ n),
      p ^ (m_inv 0 - m_inv (2 * R)) • x = 0 := fun x ↦ by
    apply eSha.injective
    rw [map_nsmul, map_zero]
    rcases eSha x with ⟨qn, qp⟩
    apply Prod.ext
    · have h1 : ordExp p qn ≤ m_inv 0 - m_inv (2 * R) := by
        have hle := (ordExp_le_expExp (p := p) qn).trans hexp_bd.1
        have h2 : m_inv (2 * R) ≤ m_inv 1 := by
          by_cases hR0 : R = 0
          · subst hR0; rw [hR_stab 1 (by omega)]
          · exact hm_le_anti (by omega)
        omega
      exact (pow_nsmul_eq_zero_iff_ordExp_le
        (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := n) qn) _).mpr h1
    · have h1 : ordExp p qp ≤ m_inv 0 - m_inv (2 * R) := by
        have hle := (ordExp_le_expExp (p := p) qp).trans hexp_bd.2
        have h2 : m_inv 1 ≤ m_inv 0 := hm_anti 0
        have h3 : m_inv (2 * R) ≤ m_inv 2 := by
          by_cases hR0 : R = 0
          · subst hR0; rw [hR_stab 2 (by omega)]
          · exact hm_le_anti (by omega)
        omega
      exact (pow_nsmul_eq_zero_iff_ordExp_le
        (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := n) qp) _).mpr h1
  refine ⟨m_inv, R, Qneg, QposMod, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    by omega, hm_anti, hR_stab, ⟨eSha⟩, hQneg_bd, hQpos_bd, ?_, hexp_all, ?_⟩
  · rw [hcard_sha]
    exact Nat.pow_dvd_pow p hlen_bd
  · intro heq
    rw [hcard_sha] at heq
    have hlen_eq := Nat.pow_right_injective hp.out.two_le heq
    obtain ⟨-, -, ⟨eProd⟩⟩ := hstruct hlen_eq
    exact ⟨eSha.trans eProd⟩

/-- **Kolyvagin's Structure Theorem over `K` under `GoodOrVanishingAtPow`**. -/
theorem kolyvagin_deep_structure_over_K {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), GoodOrVanishingAtPow W p w)
    (h2 : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} (hε : ε * ε = 1) {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood ε yK)
    {m : ℕ} (h5 : ∀ Q : (W⁄K).toAffine.Point, p ^ (m + 1) • Q ≠ yK)
    {n : ℕ} (hn : m + 1 ≤ n) :
    ∃ (m_inv : ℕ → ℕ) (R : ℕ) (Qneg Qpos : Type)
      (_ : AddCommGroup Qneg) (_ : Module (ZMod (p ^ n)) Qneg) (_ : Finite Qneg)
      (_ : AddCommGroup Qpos) (_ : Module (ZMod (p ^ n)) Qpos) (_ : Finite Qpos),
      (m_inv 0 ≤ m) ∧
      (∀ r, m_inv (r + 1) ≤ m_inv r) ∧
      (∀ r, 2 * R ≤ r → m_inv r = m_inv (2 * R)) ∧
      Nonempty (AddSubgroup.torsionBy (W⁄K).sha (p ^ n) ≃+ Qneg × Qpos) ∧
      (∀ k, invFactorExp p Qneg (2 * k) ≤ m_inv (2 * k) - m_inv (2 * k + 1)) ∧
      (∀ k, invFactorExp p Qpos (2 * k) ≤ m_inv (2 * k + 1) - m_inv (2 * k + 2)) ∧
      (Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p ^ n)) ∣ p ^ (2 * (m_inv 0 - m_inv (2 * R)))) ∧
      (∀ x : AddSubgroup.torsionBy (W⁄K).sha (p ^ n), p ^ (m_inv 0 - m_inv (2 * R)) • x = 0) ∧
      (Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p ^ n)) = p ^ (2 * (m_inv 0 - m_inv (2 * R))) →
        Nonempty (AddSubgroup.torsionBy (W⁄K).sha (p ^ n) ≃+
          ((r : Fin (2 * R)) → ZMod (p ^ (m_inv r - m_inv (r + 1))) ×
            ZMod (p ^ (m_inv r - m_inv (r + 1)))))) :=
  kolyvagin_deep_structure_over_K_of_vanishing hK hdiscr σ₀ W hp2
    (fun w N ↦ descentClassesVanishAt_pow_of_goodOrVanishingAtPow hK W w (hloc w) N)
    h2 hB₁ hε pts h5 hn

/-- **Unconditional `p ^ m` exponent bound on `Ш(E/K)[p^∞]`** (rules out `ℤ/p^{m+1}` — in
particular, for `m = 1`, `Ш(E/K)[p^∞] = Ш(E/K)[p]`, unconditionally ruling out `ℤ/p²`!). -/
theorem kolyvagin_deep_sha_exponent_over_K {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), GoodOrVanishingAtPow W p w)
    (h2 : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} (hε : ε * ε = 1) {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood ε yK)
    {m : ℕ} (h5 : ∀ Q : (W⁄K).toAffine.Point, p ^ (m + 1) • Q ≠ yK) :
    ∀ (n : ℕ) (x : AddSubgroup.torsionBy (W⁄K).sha (p ^ n)), p ^ m • x = 0 := by
  intro n x
  by_cases hn : m + 1 ≤ n
  · obtain ⟨m_inv, R, _, _, _, _, _, _, _, _, hm0, _, _, _, _, _, _, hexp, _⟩ :=
      kolyvagin_deep_structure_over_K hK hdiscr σ₀ W hp2 hloc h2 hB₁ hε pts h5 hn
    have hle : m_inv 0 - m_inv (2 * R) ≤ m := by omega
    rw [show m = (m_inv 0 - m_inv (2 * R)) + (m - (m_inv 0 - m_inv (2 * R))) by omega,
      pow_add, mul_nsmul, hexp x, smul_zero]
  · obtain ⟨m_inv, R, _, _, _, _, _, _, _, _, hm0, _, _, _, _, _, _, hexp, _⟩ :=
      kolyvagin_deep_structure_over_K hK hdiscr σ₀ W hp2 hloc h2 hB₁ hε pts h5 (n := m + 1) le_rfl
    have hx_n : p ^ n • x.1 = 0 :=
      AddSubgroup.torsionBy.nsmul_iff.mp (by simpa only [Nat.cast_pow] using x.2)
    have hx_mem : x.1 ∈ AddSubgroup.torsionBy (W⁄K).sha (p ^ (m + 1)) := by
      rw [← Nat.cast_pow, AddSubgroup.torsionBy.nsmul_iff,
        show m + 1 = n + (m + 1 - n) by omega, pow_add, mul_nsmul, hx_n, smul_zero]
    have h0 := hexp ⟨x.1, hx_mem⟩
    have hle : m_inv 0 - m_inv (2 * R) ≤ m := by omega
    apply Subtype.ext
    have hval : p ^ (m_inv 0 - m_inv (2 * R)) • x.1 = 0 := congrArg Subtype.val h0
    change p ^ m • x.1 = 0
    rw [show m = (m_inv 0 - m_inv (2 * R)) + (m - (m_inv 0 - m_inv (2 * R))) by omega,
      pow_add, mul_nsmul, hval, smul_zero]

end TauTrack.KolyvaginDeep
