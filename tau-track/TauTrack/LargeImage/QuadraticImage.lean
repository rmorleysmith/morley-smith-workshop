module

public import TauTrack.LargeImage.TorsionCoeffBridge
public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension

/-!
# Large image over a quadratic field

Let `ρ̄ = galRep W p` be onto `GL(E[p])`, `p` odd, and let `α ∈ ℚ̄` with `α² = d ∈ ℤ`, so that
`G_K = Stab(α)` for `K = ℚ(α)`. Suppose some prime `q ≠ p` has `v_q(d)` odd. Then `ρ̄(G_K)` is
still all of `GL(E[p])` (`galRep_stabilizer_surjective`).

* **Squares.** Every `σ ∈ G_ℚ` sends `α` to `±α`, so `σ² ∈ G_K` (`apply_apply_eq`). Hence
  `ρ̄(G_K)` contains the square of every element of `GL(E[p])`.
* **Transvections and no stable line.** For `v ≠ 0` pick `w ∉ 𝔽_p v` and a linear form `f` with
  `f v ≠ 0`, `f w = 0`. The transvection `t = 1 + f(·) w` has `t² v = v + 2 f(v) w ∉ 𝔽_p v`, and
  `t²` is again a transvection (`exists_transvection_sq`). So `ρ̄(G_K)` has no stable line and
  contains a transvection.
* **Determinant.** `det ρ̄ = ω`. Inertia at `q` moves `√d` (`v_q(d)` odd, `exists_inertia_move`
  with exponent 2, wild if `q = 2`) and fixes `μ_p` (`q ≠ p`); its image `σ₀ ∈ G_ℚ` has
  `ω(σ₀) = 1`, `σ₀ α = −α` (`exists_omega_eq_one_apply_ne`). For `τ ∉ G_K`, `τσ₀ ∈ G_K` and
  `ω(τσ₀) = ω(τ)`, so `ω` stays onto on `G_K`. This is `K ⊄ ℚ(μ_p)`, read through ramification.

`eq_top_of_transvection` then gives `ρ̄(G_K) = GL(E[p])`. The condition on `q` holds for every
quadratic `K` other than `ℚ(i)`, `ℚ(√p)` and `ℚ(√−p)`; in particular for `K ≠ ℚ(√p*)` except
`ℚ(i)` and `ℚ(√−p*)`.

Over an abstract quadratic field `K = ℚ(β)`, `β² = d`, the same holds in TauCeti's coefficients
over `K` (`torsionCoeff_surjective_quadratic`): this is `RhoBarSurjective (W⁄K) p` of
`TauTrack.Kolyvagin`. TauCeti's `galoisSubgroupEquiv` identifies `G_K` with the subgroup of `G_ℚ`
fixing an embedding of `K`, and `torsionCoeffBaseChange` identifies `E(ℚˢ)[p]` with `E(Kˢ)[p]`.

Instances: 11a1 over `ℚ(√−7)` at `p = 3` (`q = 7`), and over `ℚ(√−2)` at `p = 7` (`q = 2`, wild
inertia), both inside `Gal(ℚ̄/ℚ)` (`galRep_stabilizer_surjective_11a1_three`, `..._seven`) and over
any `K` with `[K : ℚ] = 2` containing `√−7`, resp. `√−2`
(`torsionCoeff_surjective_11a1_three_quadratic`, `..._seven_quadratic`).

Classical: Serre (1972), §5; the route through inertia at `q` replaces the quadratic subfield of
`ℚ(μ_p)`.
-/

@[expose] public section

open Module TauCeti WeierstrassCurve TauCeti.WorkedExamples
open scoped Classical

namespace TauTrack.LargeImage

open TauTrack.HodgeRho.LocalFrobenius

local notation "Qbar" => AlgebraicClosure ℚ

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Linear algebra: squares of transvections -/

section Linear

variable {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

theorem two_ne_zero_zmod (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)

/-- **A square transvection moving `v` off its line**, in dimension 2. -/
theorem exists_transvection_sq (hp2 : p ≠ 2) (h2 : finrank (ZMod p) V = 2) {v : V} (hv : v ≠ 0) :
    ∃ t : V ≃ₗ[ZMod p] V, (t * t) v ∉ Submodule.span (ZMod p) {v} ∧
      ∀ x, (t * t) ((t * t) x - x) = (t * t) x - x := by
  have hne : Submodule.span (ZMod p) {v} ≠ ⊤ := by
    intro h
    have := finrank_span_singleton (K := ZMod p) hv
    rw [h, finrank_top, h2] at this
    exact absurd this (by norm_num)
  obtain ⟨w, hw⟩ := SetLike.exists_notMem_of_ne_top _ hne
  have hvw : v ∉ Submodule.span (ZMod p) {w} := by
    intro h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h
    have hc : c ≠ 0 := by rintro rfl; exact hv (zero_smul _ _)
    exact hw (Submodule.mem_span_singleton.2 ⟨c⁻¹, by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]⟩)
  obtain ⟨f, hfv, hfw⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hvw inferInstance
  have hfw0 : f w = 0 := by
    have : f w ∈ (Submodule.span (ZMod p) {w}).map f :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self w)
    rwa [hfw, Submodule.mem_bot] at this
  set t := LinearEquiv.transvection hfw0
  have ht (x : V) : (t * t) x = x + (2 * f x) • w := by
    change t (t x) = _
    simp only [t, LinearEquiv.transvection.apply, map_add, map_smul, hfw0]
    module
  refine ⟨t, fun h ↦ hw ?_, fun x ↦ ?_⟩
  · rw [ht] at h
    have h' : (2 * f v) • w ∈ Submodule.span (ZMod p) {v} := by
      have := Submodule.sub_mem _ h (Submodule.mem_span_singleton_self v)
      rwa [add_sub_cancel_left] at this
    have h2f : 2 * f v ≠ 0 := mul_ne_zero (two_ne_zero_zmod hp2) hfv
    have := Submodule.smul_mem _ (2 * f v)⁻¹ h'
    rwa [smul_smul, inv_mul_cancel₀ h2f, one_smul] at this
  · rw [ht x, add_sub_cancel_left, ht, map_smul, hfw0, smul_zero, mul_zero, zero_smul, add_zero]

end Linear

/-! ### Galois theory of `ℚ(√d)` -/

section Quadratic

variable {d : ℤ} {α : Qbar}

/-- Every `σ` sends `α` to `±α`, so `σ²` fixes `α`. -/
theorem apply_eq_or_eq_neg (hα : α ^ 2 = d) (σ : Gal(Qbar/ℚ)) : σ α = α ∨ σ α = -α := by
  refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
  rw [← map_pow, hα, map_intCast]

theorem apply_apply_eq (hα : α ^ 2 = d) (σ : Gal(Qbar/ℚ)) : σ (σ α) = α := by
  rcases apply_eq_or_eq_neg hα σ with h | h
  · rw [h, h]
  · rw [h, map_neg, h, neg_neg]

theorem apply_apply_eq_of_ne (hα : α ^ 2 = d) {σ τ : Gal(Qbar/ℚ)} (hσ : σ α ≠ α)
    (hτ : τ α ≠ α) : σ (τ α) = α := by
  have hσ' := (apply_eq_or_eq_neg hα σ).resolve_left hσ
  rw [(apply_eq_or_eq_neg hα τ).resolve_left hτ, map_neg, hσ', neg_neg]

theorem mem_stabilizer_iff {σ : Gal(Qbar/ℚ)} :
    σ ∈ MulAction.stabilizer Gal(Qbar/ℚ) α ↔ σ α = α := by
  rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]

/-- **Inertia at `q` moves `√d` and fixes `μ_p`** when `v_q(d)` is odd and `q ≠ p`. -/
theorem exists_omega_eq_one_apply_ne (hd0 : d ≠ 0) (hα : α ^ 2 = d) {q : ℕ} [Fact q.Prime]
    (hqp : q ≠ p) (hdq : ¬ 2 ∣ padicValInt q d) :
    ∃ σ : Gal(Qbar/ℚ), omegaG p σ = 1 ∧ σ α ≠ α := by
  set u : ℚ_[q]ˣ := Units.mk0 (d : ℚ_[q]) (Int.cast_ne_zero.2 hd0)
  have hv : ¬ ((2 : ℕ) : ℤ) ∣ (u : ℚ_[q]).valuation := by
    rw [Units.val_mk0, Padic.valuation_intCast]
    exact_mod_cast hdq
  have hx : (iota (p := q) α) ^ 2 = algebraMap ℚ_[q] _ (u : ℚ_[q]) := by
    rw [← map_pow, hα, map_intCast, Units.val_mk0, map_intCast]
  obtain ⟨τ, hτ, -, hτx⟩ := exists_inertia_move (p := 2) u hv hx
  refine ⟨glob τ, omegaG_glob_inertia hqp hτ, fun h ↦ hτx ?_⟩
  rw [← iota_glob, h]

end Quadratic

/-! ### The image of `G_K` -/

variable (W : WeierstrassCurve ℚ) [W.IsElliptic]

/-- **`ρ̄(G_K) = GL(E[p])`** for `K = ℚ(α)`, `α² = d`, when `ρ̄(G_ℚ) = GL(E[p])`, `p` is odd and
some prime `q ≠ p` has `v_q(d)` odd. -/
theorem galRep_map_stabilizer_eq_top (hp2 : p ≠ 2) (hs : Function.Surjective (galRep W p))
    {d : ℤ} (hd0 : d ≠ 0) {α : Qbar} (hα : α ^ 2 = d) {q : ℕ} [Fact q.Prime] (hqp : q ≠ p)
    (hdq : ¬ 2 ∣ padicValInt q d) :
    (MulAction.stabilizer Gal(Qbar/ℚ) α).map (galRep W p) = ⊤ := by
  have hN : (p : Qbar) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  obtain ⟨b⟩ := nonempty_basis_torsionBy (W⁄Qbar) p hN
  have h2 : finrank (ZMod p) (torsQ W p) = 2 := by
    rw [finrank_eq_card_basis b, Fintype.card_fin]
  set H := (MulAction.stabilizer Gal(Qbar/ℚ) α).map (galRep W p)
  have hsq (s : torsQ W p ≃ₗ[ZMod p] torsQ W p) : s * s ∈ H := by
    obtain ⟨σ, rfl⟩ := hs s
    exact ⟨σ * σ, mem_stabilizer_iff.2 (apply_apply_eq hα σ), map_mul _ _ _⟩
  have hirr (v : torsQ W p) (hv : v ≠ 0) : ∃ k ∈ H, k v ∉ Submodule.span (ZMod p) {v} := by
    obtain ⟨t, ht, -⟩ := exists_transvection_sq hp2 h2 hv
    exact ⟨t * t, hsq t, ht⟩
  have : Nontrivial (torsQ W p) := Module.nontrivial_of_finrank_pos (by rw [h2]; norm_num)
  obtain ⟨v, hv⟩ := exists_ne (0 : torsQ W p)
  obtain ⟨t, ht, hun⟩ := exists_transvection_sq hp2 h2 hv
  refine eq_top_of_transvection h2 H hirr (hsq t) hun
    ⟨v, fun h ↦ ht (by rw [h]; exact Submodule.mem_span_singleton_self v)⟩ fun u ↦ ?_
  obtain ⟨τ, hτ⟩ := omegaG_surjective (p := p) u
  obtain ⟨σ₀, hσ₀, hσ₀α⟩ := exists_omega_eq_one_apply_ne hd0 hα hqp hdq
  by_cases hτα : τ α = α
  · exact ⟨galRep W p τ, ⟨τ, mem_stabilizer_iff.2 hτα, rfl⟩, by rw [det_galRep, hτ]⟩
  · refine ⟨galRep W p (τ * σ₀), ⟨τ * σ₀, mem_stabilizer_iff.2 ?_, rfl⟩, ?_⟩
    · exact apply_apply_eq_of_ne hα hτα hσ₀α
    · rw [det_galRep, map_mul, hσ₀, mul_one, hτ]

/-- **Every element of `GL(E[p])` is `ρ̄(σ)` with `σ ∈ G_K`**, `K = ℚ(α)`. -/
theorem galRep_stabilizer_surjective (hp2 : p ≠ 2) (hs : Function.Surjective (galRep W p))
    {d : ℤ} (hd0 : d ≠ 0) {α : Qbar} (hα : α ^ 2 = d) {q : ℕ} [Fact q.Prime] (hqp : q ≠ p)
    (hdq : ¬ 2 ∣ padicValInt q d) (g : torsQ W p ≃ₗ[ZMod p] torsQ W p) :
    ∃ σ : Gal(Qbar/ℚ), σ α = α ∧ galRep W p σ = g := by
  have h := galRep_map_stabilizer_eq_top W hp2 hs hd0 hα hqp hdq
  obtain ⟨σ, hσ, hg⟩ := Subgroup.mem_map.1 (h ▸ Subgroup.mem_top g)
  exact ⟨σ, mem_stabilizer_iff.1 hσ, hg⟩

/-- **In TauCeti's coefficients over `K = ℚ(α)`**: every additive automorphism of `E(ℚˢ)[p]` is
the action of some `σ ∈ Gal(ℚˢ/ℚ)` fixing `α`. -/
theorem torsionCoeff_stabilizer_surjective (hp2 : p ≠ 2) (hs : Function.Surjective (galRep W p))
    {d : ℤ} (hd0 : d ≠ 0) {α : Qbar} (hα : α ^ 2 = d) {q : ℕ} [Fact q.Prime] (hqp : q ≠ p)
    (hdq : ¬ 2 ∣ padicValInt q d) (A : W.TorsionCoeff p ≃+ W.TorsionCoeff p) :
    ∃ σ : Gal(Qbar/ℚ), σ α = α ∧
      ∀ P : W.TorsionCoeff p, absoluteGaloisGroupRestrictEquiv ℚ σ • P = A P := by
  set e := sepTorsEquiv W p
  set B : torsQ W p ≃+ torsQ W p := e.symm.trans (A.trans e)
  obtain ⟨σ, hσα, hσ⟩ := galRep_stabilizer_surjective W hp2 hs hd0 hα hqp hdq
    (B.toLinearEquiv fun c x ↦ ZMod.map_smul B c x)
  refine ⟨σ, hσα, fun P ↦ e.injective ?_⟩
  rw [sepTorsEquiv_smul, hσ]
  change B (e P) = e (A P)
  simp [B]

/-! ### Over an abstract quadratic field -/

section Field

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- **`ρ̄_{E,p}` stays onto over `K`, in TauCeti's coefficients over `K`**: for `K = ℚ(β)`
quadratic with `β² = d`, every additive automorphism of `E(Kˢ)[p]` is the action of some
`g ∈ G_K`. This is `RhoBarSurjective (W⁄K) p` of `TauTrack.Kolyvagin` unfolded. Embed `K` in `ℚˢ`
by `σ₀`; TauCeti identifies `G_K` with the subgroup of `G_ℚ` fixing `σ₀(K)`
(`galoisSubgroupEquiv`) and `E(ℚˢ)[p]` with `E(Kˢ)[p]` (`torsionCoeffBaseChange`). -/
theorem torsionCoeff_surjective_quadratic (hp2 : p ≠ 2) (hs : Function.Surjective (galRep W p))
    (hK : finrank ℚ K = 2) {β : K} (hβ : β ∉ Set.range (algebraMap ℚ K)) {d : ℤ}
    (hβd : β ^ 2 = d) {q : ℕ} [Fact q.Prime] (hqp : q ≠ p) (hdq : ¬ 2 ∣ padicValInt q d) :
    ∀ A : (W⁄K).TorsionCoeff p ≃+ (W⁄K).TorsionCoeff p,
      ∃ g : AbsoluteGaloisGroup K, ∀ P : (W⁄K).TorsionCoeff p, g • P = A P := by
  intro A
  have : FiniteDimensional ℚ K := Module.finite_of_finrank_eq_succ hK
  let σ₀ : K →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  let e : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K := separableClosureAlgEquiv ℚ K σ₀
  let b : W.TorsionCoeff p ≃+ (W⁄K).TorsionCoeff p := AddEquiv.ofBijective
    (W.torsionCoeffBaseChange e p) (W.torsionCoeffBaseChange_bijective p
      (separableClosureAlgEquiv ℚ K σ₀).bijective)
  have hd0 : d ≠ 0 := by
    rintro rfl
    refine hβ ⟨0, ?_⟩
    rw [map_zero, eq_comm, ← pow_eq_zero_iff two_ne_zero, hβd, Int.cast_zero]
  set α : Qbar := (separableClosure ℚ Qbar).val (σ₀ β)
  have hα : α ^ 2 = d := by rw [← map_pow, ← map_pow, hβd, map_intCast, map_intCast]
  obtain ⟨σ, hσα, hσ⟩ :=
    torsionCoeff_stabilizer_surjective W hp2 hs hd0 hα hqp hdq (b.trans (A.trans b.symm))
  set σ' := absoluteGaloisGroupRestrictEquiv ℚ σ
  have hmem : σ' ∈ galoisSubgroup ℚ K σ₀ := by
    rw [mem_galoisSubgroup_iff_apply_eq_of_finrank_eq_two ℚ K σ₀ hK hβ]
    exact Subtype.ext (by rw [coe_absoluteGaloisGroupRestrictEquiv_apply]; exact hσα)
  set g := (galoisSubgroupEquiv ℚ K σ₀).symm ⟨σ', hmem⟩
  have hg : absoluteGaloisGroupMap e g = σ' := by
    rw [absoluteGaloisGroupMap_separableClosureAlgEquiv]
    exact congrArg Subtype.val ((galoisSubgroupEquiv ℚ K σ₀).apply_symm_apply _)
  refine ⟨g, fun P ↦ ?_⟩
  obtain ⟨Q, rfl⟩ := b.surjective P
  change g • W.torsionCoeffBaseChange e p Q = A (b Q)
  rw [← torsionCoeffBaseChange_smul, hg, hσ]
  exact b.apply_symm_apply _

end Field

/-! ### 11a1 over `ℚ(√−7)` and `ℚ(√−2)` -/

/-- **11a1 over `ℚ(√−7)`, `p = 3`**: `ρ̄_{E,3}(G_K) = GL(E[3])`. -/
theorem galRep_stabilizer_surjective_11a1_three {α : Qbar} (hα : α ^ 2 = -7)
    (g : torsQ (curve11a2⁄ℚ) 3 ≃ₗ[ZMod 3] torsQ (curve11a2⁄ℚ) 3) :
    ∃ σ : Gal(Qbar/ℚ), σ α = α ∧ galRep (curve11a2⁄ℚ) 3 σ = g := by
  have := isElliptic_curve11a2
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine galRep_stabilizer_surjective _ (by norm_num) (galRep_surjective_11a1 (by norm_num)
    (by norm_num)) (d := -7) (by norm_num) (by rw [hα]; norm_num) (q := 7) (by norm_num) ?_ g
  simp [padicValInt]

/-- **11a1 over `ℚ(√−2)`, `p = 7`**: `ρ̄_{E,7}(G_K) = GL(E[7])`; the element of `G_ℚ` moving
`√−2` and fixing `μ₇` is wild inertia at 2. -/
theorem galRep_stabilizer_surjective_11a1_seven {α : Qbar} (hα : α ^ 2 = -2)
    (g : torsQ (curve11a2⁄ℚ) 7 ≃ₗ[ZMod 7] torsQ (curve11a2⁄ℚ) 7) :
    ∃ σ : Gal(Qbar/ℚ), σ α = α ∧ galRep (curve11a2⁄ℚ) 7 σ = g := by
  have := isElliptic_curve11a2
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine galRep_stabilizer_surjective _ (by norm_num) (galRep_surjective_11a1 (by norm_num)
    (by norm_num)) (d := -2) (by norm_num) (by rw [hα]; norm_num) (q := 2) (by norm_num) ?_ g
  simp [padicValInt]

/-- `β² = −c` with `c > 0` keeps `β` out of `ℚ`. -/
theorem notMem_range_of_sq_eq_neg {K : Type*} [Field K] [Algebra ℚ K] {β : K} {c : ℕ}
    (hc : 0 < c) (hβ : β ^ 2 = -(c : ℤ)) : β ∉ Set.range (algebraMap ℚ K) := by
  rintro ⟨r, rfl⟩
  have h : r ^ 2 = -(c : ℚ) := (algebraMap ℚ K).injective (by rw [map_pow, hβ]; simp)
  have : (0 : ℚ) < c := by exact_mod_cast hc
  nlinarith [sq_nonneg r]

/-- **11a1 over any `K ≅ ℚ(√−7)`, `p = 3`**, in TauCeti's coefficients over `K`. -/
theorem torsionCoeff_surjective_11a1_three_quadratic {K : Type*} [Field K] [Algebra ℚ K]
    (hK : finrank ℚ K = 2) {β : K} (hβ : β ^ 2 = -7) :
    ∀ A : ((curve11a2⁄ℚ)⁄K).TorsionCoeff 3 ≃+ ((curve11a2⁄ℚ)⁄K).TorsionCoeff 3,
      ∃ g : AbsoluteGaloisGroup K, ∀ P : ((curve11a2⁄ℚ)⁄K).TorsionCoeff 3, g • P = A P := by
  have := isElliptic_curve11a2
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hβ' : β ^ 2 = ((-7 : ℤ) : K) := by rw [hβ]; norm_num
  refine torsionCoeff_surjective_quadratic _ (by norm_num) (galRep_surjective_11a1 (by norm_num)
    (by norm_num)) hK (notMem_range_of_sq_eq_neg (c := 7) (by norm_num) (by rw [hβ']; norm_num))
    hβ' (q := 7) (by norm_num) ?_
  simp [padicValInt]

/-- **11a1 over any `K ≅ ℚ(√−2)`, `p = 7`**, in TauCeti's coefficients over `K`. -/
theorem torsionCoeff_surjective_11a1_seven_quadratic {K : Type*} [Field K] [Algebra ℚ K]
    (hK : finrank ℚ K = 2) {β : K} (hβ : β ^ 2 = -2) :
    ∀ A : ((curve11a2⁄ℚ)⁄K).TorsionCoeff 7 ≃+ ((curve11a2⁄ℚ)⁄K).TorsionCoeff 7,
      ∃ g : AbsoluteGaloisGroup K, ∀ P : ((curve11a2⁄ℚ)⁄K).TorsionCoeff 7, g • P = A P := by
  have := isElliptic_curve11a2
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hβ' : β ^ 2 = ((-2 : ℤ) : K) := by rw [hβ]; norm_num
  refine torsionCoeff_surjective_quadratic _ (by norm_num) (galRep_surjective_11a1 (by norm_num)
    (by norm_num)) hK (notMem_range_of_sq_eq_neg (c := 2) (by norm_num) (by rw [hβ']; norm_num))
    hβ' (q := 2) (by norm_num) ?_
  simp [padicValInt]

end TauTrack.LargeImage
