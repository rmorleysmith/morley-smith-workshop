module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
public import TauTrack.S69.CycloTwelve

/-!
# Ideal sums as weighted sums over the lattice points of the fundamental cone

When `𝓞_K` is a principal ideal ring every nonzero ideal is `(α)`, with `α` unique up to a unit,
and Mathlib's fundamental cone fixes `α` up to a root of unity. A sum over the ideals of norm
`≤ x` is therefore a sum over the points of `𝓞_K` in a dilated cone, each ideal met `w_K` times.
This is the counting half of Hecke's dictionary (`CrossDictionary` in `PsiCrossDictionary.lean`).

* **The cone at height `x`** (`mem_smul_normLeOne_inter_iff`): the points of
  `x^{1/n} • normLeOne K ∩ 𝓞_K`, `n = [K : ℚ]`, are the points of Mathlib's `integerSet K` of
  norm `≤ x`, since `N(c v) = |c|ⁿ N(v)` and the cone is stable under `c ≠ 0`.
* **The sum transfer** (`torsionOrder_mul_idealSummatory_eq_finsum`): if `F(α) = w((α))` for
  every nonzero `α ∈ 𝓞_K`, then `w_K · Σ_{N𝔞 ≤ x} w(𝔞) = Σ_{v ∈ x^{1/n} normLeOne K ∩ 𝓞_K} F(v)`,
  `w_K = torsionOrder K`. Mathlib's `integerSetEquiv` identifies `integerSet K` with (nonzero
  principal ideals) × (roots of unity), sending `α` to `(α)`, of norm `|N(α)|`.
* `torsionOrder_Kz`: `ℚ(ζ₁₂)` has `12` roots of unity (Mathlib's
  `IsCyclotomicExtension.Rat.torsionOrder_eq`).
* **The lattice `m𝓞_K`** (`scaledLattice`): the image of the ideal `(m)` (`scaledIdeal`) in the
  mixed space, as Mathlib's `idealLattice`; a discrete `ℤ`-lattice of full rank inside the image
  of `𝓞_K` (`scaledLattice_le`), whose translates through points of `𝓞_K` are the residue classes
  mod `m` (`mem_vadd_scaledLattice_iff`: `α ∈ β + m𝓞_K ↔ m ∣ α − β`).

For `K = ℚ(ζ₁₂)`, of class number one (S69's `isPrincipalIdealRing`), the transfer reads
`12 · Σ_{N𝔞 ≤ x} w(𝔞) = Σ_{v ∈ x^{1/4} normLeOne ∩ 𝓞} F(v)`, and a weight depending on `α mod 12`
splits the right side over the translates of `scaledLattice Kz 12`.

Searched 8 Dec 2026 before building: Mathlib's `FundamentalCone.lean` has the counts
(`card_isPrincipal_norm_eq_mul_torsion`, `card_isPrincipal_dvd_norm_le`) but no weighted sum;
Tau Ceti's `DedekindZeta/UnitQuotient.lean` transfers Dirichlet series (`tsum`), not partial
sums; the octo query "sum over ideals of norm at most x equals sum over points of fundamental cone
integer lattice divided by torsion order" returns only the counts; nothing in our corpus or in
`morley-smith-formal` (`git grep` of origin/main for `integerSetEquiv`, `idealSummatory`).

Classical sources: Hecke, *Eine neue Art von Zetafunktionen* (1918, 1920); Lang, *Algebraic
Number Theory*, Ch. VI §3.
-/

@[expose] public section

open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open NumberField.Units Module
open scoped Pointwise nonZeroDivisors

namespace TauTrack.HodgeRho.IdealConeSum

variable {K : Type*} [Field K] [NumberField K]

/-- **The cone at height `x`**: `x^{1/n} • normLeOne K ∩ 𝓞_K` is the set of points of
`integerSet K` of norm at most `x`. -/
theorem mem_smul_normLeOne_inter_iff {x : ℝ} (hx : 0 < x) (v : mixedSpace K) :
    v ∈ (x ^ (1 / (finrank ℚ K : ℝ))) • normLeOne K ∩
        (mixedEmbedding.integerLattice K : Set (mixedSpace K)) ↔
      v ∈ integerSet K ∧ mixedEmbedding.norm v ≤ x := by
  set c : ℝ := x ^ (1 / (finrank ℚ K : ℝ)) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hx _
  have hn : finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have hcn : c ^ finrank ℚ K = x := by
    rw [hc, one_div, Real.rpow_inv_natCast_pow hx.le hn]
  have h : |c⁻¹| ^ finrank ℚ K * mixedEmbedding.norm v ≤ 1 ↔ mixedEmbedding.norm v ≤ x := by
    rw [abs_inv, abs_of_pos hc0, inv_pow, hcn, inv_mul_le_iff₀ hx, mul_one]
  rw [Set.mem_inter_iff, Set.mem_smul_set_iff_inv_smul_mem₀ hc0.ne', mem_normLeOne,
    smul_mem_iff_mem (inv_ne_zero hc0.ne'), mixedEmbedding.norm_smul, h, integerSet,
    Set.mem_inter_iff]
  tauto

variable (K) in
/-- **The sum transfer.** For `𝓞_K` principal and `F(α) = w((α))` on nonzero `α ∈ 𝓞_K`,
`w_K · Σ_{N𝔞 ≤ x} w(𝔞)` is the sum of `F` over the points of `𝓞_K` in `x^{1/n} • normLeOne K`. -/
theorem torsionOrder_mul_idealSummatory_eq_finsum [IsPrincipalIdealRing (𝓞 K)]
    (w : (Ideal (𝓞 K))⁰ → ℂ) (F : mixedSpace K → ℂ)
    (hF : ∀ a : (𝓞 K)⁰, F (mixedEmbedding K ((a : 𝓞 K) : K)) =
      w ⟨Ideal.span {(a : 𝓞 K)}, Ideal.span_singleton_nonZeroDivisors.mpr a.2⟩)
    {x : ℝ} (hx : 0 < x) :
    (torsionOrder K : ℂ) * TauCeti.idealSummatory K w x =
      ∑ᶠ v ∈ (x ^ (1 / (finrank ℚ K : ℝ))) • normLeOne K ∩
        (mixedEmbedding.integerLattice K : Set (mixedSpace K)), F v := by
  have hS : (x ^ (1 / (finrank ℚ K : ℝ))) • normLeOne K ∩
      (mixedEmbedding.integerLattice K : Set (mixedSpace K)) =
        {v | v ∈ integerSet K ∧ mixedEmbedding.norm v ≤ x} :=
    Set.ext fun v ↦ mem_smul_normLeOne_inter_iff hx v
  rw [hS]
  let S := {v | v ∈ integerSet K ∧ mixedEmbedding.norm v ≤ x}
  let P := {I : (Ideal (𝓞 K))⁰ // Submodule.IsPrincipal (I : Ideal (𝓞 K))}
  let e₁ : S ≃ {a : integerSet K // mixedEmbedding.norm (a : mixedSpace K) ≤ x} :=
    { toFun := fun v ↦ ⟨⟨v.1, v.2.1⟩, v.2.2⟩
      invFun := fun a ↦ ⟨a.1.1, a.1.2, a.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e₂ : {a : integerSet K // mixedEmbedding.norm (a : mixedSpace K) ≤ x} ≃
      {p : P × torsion K // (Ideal.absNorm (p.1.1 : Ideal (𝓞 K)) : ℝ) ≤ x} :=
    Equiv.subtypeEquiv (integerSetEquiv K) fun a ↦ by
      rw [← intNorm_coe, intNorm, integerSetEquiv_apply_fst, Ideal.absNorm_span_singleton]
  let e₃ := Equiv.prodSubtypeFstEquivSubtypeProd (β := torsion K)
    (p := fun I : P ↦ (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ≤ x)
  let N := fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K))
  let e₄ : {I : P // (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ≤ x} ≃ TauCeti.idealsLE K x :=
    { toFun := fun I ↦ ⟨I.1.1, (TauCeti.mem_normLE N).mpr I.2⟩
      invFun := fun I ↦ ⟨⟨I.1, IsPrincipalIdealRing.principal _⟩, (TauCeti.mem_normLE N).mp I.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : S ≃ TauCeti.idealsLE K x × torsion K :=
    e₁.trans (e₂.trans (e₃.trans (Equiv.prodCongrLeft fun _ ↦ e₄)))
  have he : ∀ v : S, F v = w (e v).1 := by
    intro v
    have h1 := hF (preimageOfMemIntegerSet (e₁ v).1)
    rw [mixedEmbedding_preimageOfMemIntegerSet] at h1
    exact h1.trans (congrArg w (Subtype.ext rfl))
  let := Fintype.ofFinite (torsion K)
  rw [← finsum_set_coe_eq_finsum_mem, finsum_congr he,
    finsum_comp_equiv e (f := fun q : TauCeti.idealsLE K x × torsion K ↦ w q.1),
    finsum_eq_sum_of_fintype, Fintype.sum_prod_type, TauCeti.idealSummatory_apply]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, torsionOrder, Nat.card_eq_fintype_card, Finset.sum_coe_sort]

/-- `ℚ(ζ₁₂)` has twelve roots of unity. -/
theorem torsionOrder_Kz : (torsionOrder TauTrack.S69.CycloTwelve.Kz : ℕ) = 12 := by
  rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := 12), ite_eq_left (by decide)]

/-! ### The lattice `m𝓞_K` -/

variable (K) in
/-- The ideal `m𝓞_K`, a nonzero divisor among the ideals. -/
noncomputable def scaledIdeal (m : ℕ) [NeZero m] : (Ideal (𝓞 K))⁰ :=
  ⟨Ideal.span {(m : 𝓞 K)}, Ideal.span_singleton_nonZeroDivisors.mpr
    (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne m)))⟩

variable (K) in
/-- **The lattice `m𝓞_K`** in the mixed space: Mathlib's `idealLattice` of the ideal `(m)`. -/
noncomputable def scaledLattice (m : ℕ) [NeZero m] : Submodule ℤ (mixedSpace K) :=
  mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K (scaledIdeal K m))

instance (m : ℕ) [NeZero m] : DiscreteTopology (scaledLattice K m) :=
  inferInstanceAs (DiscreteTopology (mixedEmbedding.idealLattice K _))

open scoped Classical in
instance (m : ℕ) [NeZero m] : IsZLattice ℝ (scaledLattice K m) :=
  inferInstanceAs (IsZLattice ℝ (mixedEmbedding.idealLattice K _))

/-- A point of `𝓞_K` lies in `m𝓞_K` exactly when `m` divides it. -/
theorem mem_scaledLattice_iff (m : ℕ) [NeZero m] (a : 𝓞 K) :
    mixedEmbedding K (a : K) ∈ scaledLattice K m ↔ (m : 𝓞 K) ∣ a := by
  rw [scaledLattice, mem_idealLattice, FractionalIdeal.coe_mk0]
  simp only [SetLike.mem_coe, FractionalIdeal.mem_coeIdeal, scaledIdeal, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, h⟩
    have hza : z = a := RingOfIntegers.ext ((mixedEmbedding_injective K) h)
    rwa [← hza]
  · intro h
    exact ⟨a, ⟨a, h, rfl⟩, rfl⟩

/-- **Residue classes mod `m`**: `α ∈ β + m𝓞_K ↔ m ∣ α − β`. -/
theorem mem_vadd_scaledLattice_iff (m : ℕ) [NeZero m] (a b : 𝓞 K) :
    mixedEmbedding K (a : K) ∈
        mixedEmbedding K (b : K) +ᵥ (scaledLattice K m : Set (mixedSpace K)) ↔
      (m : 𝓞 K) ∣ a - b := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, ← map_sub,
    SetLike.mem_coe, ← mem_scaledLattice_iff]
  push_cast
  rfl

/-- `m𝓞_K ⊆ 𝓞_K` in the mixed space. -/
theorem scaledLattice_le (m : ℕ) [NeZero m] :
    scaledLattice K m ≤ mixedEmbedding.integerLattice K := by
  intro v hv
  obtain ⟨y, hy, rfl⟩ := (mem_idealLattice K _).mp hv
  rw [FractionalIdeal.coe_mk0, SetLike.mem_coe, FractionalIdeal.mem_coeIdeal] at hy
  obtain ⟨z, -, rfl⟩ := hy
  exact ⟨z, rfl⟩


end TauTrack.HodgeRho.IdealConeSum
