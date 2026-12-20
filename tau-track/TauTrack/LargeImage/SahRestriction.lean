module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Sah
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.DivisionField
public import TauTrack.LargeImage.QuadraticImage

/-!
# Restriction to `G_{K(E[p])}` is injective on `H¹(G_K, E[p])`

Let `G` act on `M` with `p • M = 0`, `p` odd, and let some `z ∈ G` act as `−1`. Then restriction
`H¹(G, M) → H¹(N, M)` to the kernel `N` of the action is injective
(`explicitRes1_fixingSubgroup_injective_of_smul_eq_neg`). This is Sah's lemma read modulo `N`:

* `z` is central modulo `N`: `(zg)⁻¹(gz)` acts trivially, since `−1` commutes with every `g`;
* `m ↦ z • m − m = −2m` is bijective, with inverse `m ↦ ((p − 1)/2) • m`
  (`bijective_neg_sub_self`).

TauCeti's `explicitRes1_injective_of_bijective` (`ContCohomology/Sah.lean`) is the cocycle
computation: a cocycle `c` with `c|_N = d m` is corrected to vanish on `N`, so on every
`(zg)⁻¹(gz)`; then `c(zg) = c(gz)` gives `2 c(g) = (1 − g) c(z)`, and `c` is a coboundary. No
inflation from `G ⧸ N` is needed; for `N = ⊥` this is Sah's lemma `H¹(G, M) = 0`
(TauCeti's `subsingleton_H1_of_commute`).

For `G = G_K` and `M = E(Kˢ)[p]`, `N = fixingSubgroup G_K E[p]` is `G_{K(E[p])}`
(`explicitRes1_fixingSubgroup_injective`); the same subgroup is the fixing subgroup of TauCeti's
division field `K(E[p])` (`explicitRes1_divisionField_injective`). For 11a1 over any `K ∋ √−7` at
`p = 3`, and over any `K ∋ √−2` at `p = 7`, the element acting as `−1` comes from
`QuadraticImage.lean` (`explicitRes1_fixingSubgroup_injective_11a1_three`, `..._seven`).

Classical: Sah (1968); the step of Kolyvagin's argument that embeds `H¹(K, E[p])` into
`Hom(G_{K(E[p])}, E[p])` (Gross, *Kolyvagin's work on modular elliptic curves*, Prop. 9.1).
-/

@[expose] public section

open TauCeti TauCeti.ContCohomology

namespace TauTrack.LargeImage

/-- **`m ↦ −m − m` is bijective on a group killed by an odd `p`**, with inverse
`m ↦ ((p − 1)/2) • m`. -/
theorem bijective_neg_sub_self {A : Type*} [AddCommGroup A] {p : ℕ} (hp : Odd p)
    (hA : ∀ a : A, p • a = 0) : Function.Bijective fun a : A ↦ -a - a := by
  obtain ⟨k, rfl⟩ := hp
  have h (a : A) : -(k • a) - k • a = a := by
    have h0 := hA a
    rw [succ_nsmul, two_mul, add_nsmul] at h0
    calc -(k • a) - k • a = -(k • a) - k • a + (k • a + k • a + a) := by rw [h0, add_zero]
      _ = a := by abel
  refine Function.bijective_iff_has_inverse.2 ⟨fun a ↦ k • a, fun a ↦ ?_, fun a ↦ h a⟩
  change k • (-a - a) = a
  rw [smul_sub, smul_neg, h]

section Generic

variable {G : Type*} [Group G] [TopologicalSpace G]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- **Restriction to the kernel of the action is injective on `H¹`** when `p • M = 0`, `p` odd,
and some `z ∈ G` acts as `−1`: Sah's lemma modulo the kernel. -/
theorem explicitRes1_fixingSubgroup_injective_of_smul_eq_neg {p : ℕ} (hp : Odd p)
    (hpM : ∀ m : M, p • m = 0) {z : G} (hz : ∀ m : M, z • m = -m) :
    Function.Injective (explicitRes1 G M (fixingSubgroup G (Set.univ : Set M))) := by
  refine explicitRes1_injective_of_bijective (z := z) _ (fun g ↦ ?_) (fun g m ↦ ?_) ?_
  · rw [mem_fixingSubgroup_iff]
    intro m _
    rw [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul, hz, hz, smul_neg]
  · rw [hz, hz, smul_neg]
  · simpa only [hz] using bijective_neg_sub_self hp hpM

end Generic

/-! ### `G_K` acting on `E(Kˢ)[p]` -/

variable {K : Type*} [Field K] (W : WeierstrassCurve K) (p : ℕ) [Fact p.Prime]

/-- **`H¹(K, E[p]) → H¹(K(E[p]), E[p])` is injective** when `p` is odd and some `g ∈ G_K` acts on
`E(Kˢ)[p]` as `−1`. Here `G_{K(E[p])}` is the subgroup of `G_K` fixing every point of
`E(Kˢ)[p]`. -/
theorem explicitRes1_fixingSubgroup_injective (hp : p ≠ 2)
    (hneg : ∃ g : AbsoluteGaloisGroup K, ∀ P : W.TorsionCoeff p, g • P = -P) :
    Function.Injective (explicitRes1 (AbsoluteGaloisGroup K) (W.TorsionCoeff p)
      (fixingSubgroup (AbsoluteGaloisGroup K) (Set.univ : Set (W.TorsionCoeff p)))) := by
  obtain ⟨g, hg⟩ := hneg
  exact explicitRes1_fixingSubgroup_injective_of_smul_eq_neg
    ((Fact.out : p.Prime).odd_of_ne_two hp) (fun P ↦ AddSubgroup.torsionBy.nsmul P) hg

omit [Fact p.Prime] in
/-- The kernel of the action of `G_K` on `E(Kˢ)[p]` is the Galois group of TauCeti's division
field `K(E[p])`. -/
theorem fixingSubgroup_univ_eq_divisionField :
    fixingSubgroup (AbsoluteGaloisGroup K) (Set.univ : Set (W.TorsionCoeff p)) =
      (W.divisionField p).fixingSubgroup := by
  ext σ
  rw [mem_fixingSubgroup_iff, WeierstrassCurve.mem_fixingSubgroup_divisionField_iff]
  simp

/-- **The same injectivity, for TauCeti's division field**: restriction
`H¹(G_K, E[p]) → H¹(G_{K(E[p])}, E[p])` is injective. -/
theorem explicitRes1_divisionField_injective (hp : p ≠ 2)
    (hneg : ∃ g : AbsoluteGaloisGroup K, ∀ P : W.TorsionCoeff p, g • P = -P) :
    Function.Injective (explicitRes1 (AbsoluteGaloisGroup K) (W.TorsionCoeff p)
      (W.divisionField p).fixingSubgroup) := by
  rw [← fixingSubgroup_univ_eq_divisionField]
  exact explicitRes1_fixingSubgroup_injective W p hp hneg

/-! ### 11a1 over `ℚ(√−7)` at `p = 3` and over `ℚ(√−2)` at `p = 7` -/

section Eleven

open TauCeti.WorkedExamples WeierstrassCurve

/-- **11a1 over any `K ∋ √−7`, `p = 3`**: restriction to `G_{K(E[3])}` is injective on
`H¹(K, E[3])`; `−1` is in the image of `G_K` (`torsionCoeff_surjective_11a1_three_quadratic`). -/
theorem explicitRes1_fixingSubgroup_injective_11a1_three {K : Type*} [Field K] [Algebra ℚ K]
    (hK : Module.finrank ℚ K = 2) {β : K} (hβ : β ^ 2 = -7) :
    Function.Injective (explicitRes1 (AbsoluteGaloisGroup K)
      (((curve11a2⁄ℚ)⁄K).TorsionCoeff 3) (fixingSubgroup (AbsoluteGaloisGroup K)
        (Set.univ : Set (((curve11a2⁄ℚ)⁄K).TorsionCoeff 3)))) :=
  explicitRes1_fixingSubgroup_injective _ 3 (by norm_num)
    (torsionCoeff_surjective_11a1_three_quadratic hK hβ (AddEquiv.neg _))

/-- **11a1 over any `K ∋ √−2`, `p = 7`**: restriction to `G_{K(E[7])}` is injective on
`H¹(K, E[7])`. -/
theorem explicitRes1_fixingSubgroup_injective_11a1_seven {K : Type*} [Field K] [Algebra ℚ K]
    (hK : Module.finrank ℚ K = 2) {β : K} (hβ : β ^ 2 = -2) :
    Function.Injective (explicitRes1 (AbsoluteGaloisGroup K)
      (((curve11a2⁄ℚ)⁄K).TorsionCoeff 7) (fixingSubgroup (AbsoluteGaloisGroup K)
        (Set.univ : Set (((curve11a2⁄ℚ)⁄K).TorsionCoeff 7)))) :=
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  explicitRes1_fixingSubgroup_injective _ 7 (by norm_num)
    (torsionCoeff_surjective_11a1_seven_quadratic hK hβ (AddEquiv.neg _))

end Eleven

end TauTrack.LargeImage
