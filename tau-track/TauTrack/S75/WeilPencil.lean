module

public import TauTrack.S75.BadFibre
public import TauTrack.Hub.RHPencil
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Data.Int.Cast.Lemmas
import all Mathlib.Tactic.Monotonicity.Attr
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Datum
import all TauCeti.LinearAlgebra.BilinearForm.BaseChange
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import all TauCeti.RingTheory.Henselian.Teichmuller.Basic
import all TauCeti.RingTheory.WittVector.Big.Basic
import all TauCeti.RingTheory.WittVector.Big.Ghost
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
import all TauTrack.CauchyDirichlet.Bell
import all TauTrack.CauchyDirichlet.Witt
import all TauTrack.Hub.HasseWeilZeta
import all TauTrack.Hub.RHPencil
import all TauTrack.S73.LambdaWitt
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Real
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.RatFuncDegree
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Assoc
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Tower
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.DivisionPolynomialSeparable
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.CoordinateRing
import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.LateDiscriminant
import TauCeti.Analysis.Contour.PolarPart.Decomposition
import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Equation
import TauCeti.GroupTheory.GroupExtension.Of.FactorSet

/-!
# S75: the Frobenius pencil is Weil's quadratic form, written in point counts

Weil's criterion says RH for `ζ` is the positivity of a quadratic form whose entries are the prime
side of the explicit formula. Over a finite field the same holds, with a finite matrix, and
`Hub/RHPencil.lean` proves it as the positivity of the Frobenius pencil
`H(f) = Σ_{α ∈ R} f(α) conj f(q/ᾱ)`. This file shows that the pencil has the explicit formula's own
entries.

* `pencilMat_eq_toeplitz`: if the roots are stable under `α ↦ q/α` (the functional equation), the
  pencil matrix is `M_ij = q^{min(i,j)} s_{|i−j|}`, with `s_d = Σ_α α^d` the power sums. After the
  scaling `cᵢ ↦ q^{i/2} cᵢ` this is the Toeplitz form `q^{−|i−j|/2} s_{|i−j|}`. Its positivity for
  all sizes is the statement that the normalised power sums are the Fourier coefficients of a
  positive measure on the circle (Carathéodory–Toeplitz).
* `ghost_ofSeries_modelPoly`: for an integral Weierstrass model, at **every** prime, the ghost
  components of the `H¹` Witt vector `y_p` (`E(y_p) = 1 − a_pX + δ_pX²`) are the point-count
  deficits `pᵏ + 1 − #(E mod p)(𝔽_{pᵏ})`; at bad primes through `S75/BadFibre.lean`.
* `ghost_modelPoly_eq_pow_add_pow`: over `ℂ`, with `α + β = a_p`, `αβ = δ_p`, they are `αᵏ + βᵏ`.
* `weil_countToeplitz_nonneg_iff`: **at a good prime, RH for `E mod p` holds iff the Toeplitz form
  `T_ij = p^{min(i,j)} t_{|i−j|}`, `t₀ = 2`, `t_d = p^d + 1 − #(E mod p)(𝔽_{p^d})`, is positive
  semidefinite.** This is Weil's criterion over `𝔽_p`, with the prime side of the explicit formula
  (point counts) as its entries.
* `countToeplitz_nonneg`: the form is positive semidefinite at every good prime, by TauCeti's Hasse
  bound (`Hub.frobenius_rh`).

The dictionary with the global criterion (account `docs/ZETA-TATE-CONSOLIDATION.md` §7.3): the
lattice `ℤ·log p` of the test sequence `c` replaces `ℝ`; the circle inversion `α ↦ q/ᾱ` replaces
`ρ ↦ 1 − ρ̄`; the Lagrange interpolation of `rh_iff_pencil_nonneg` replaces Bombieri's
concentrated test functions.

Classical: Weil (1952, *Sur les « formules explicites »*) for the explicit formula and the
criterion over number fields and function fields alike; Carathéodory and Toeplitz (1911) for
positive Toeplitz forms. S75, the check of account §7 against our framework.
-/

@[expose] public section

open Polynomial Complex ArithmeticFunction TauCeti TauCeti.BigWitt TauTrack TauTrack.CauchyDirichlet
open TauTrack.Hub

namespace TauTrack.S75

/-! ### The pencil is a Toeplitz form in the power sums -/

/-- The power sums `s_d = Σ_{α ∈ R} α^d` of a multiset of complex numbers. -/
noncomputable def rootPowerSum (R : Multiset ℂ) (d : ℕ) : ℂ := (R.map (· ^ d)).sum

/-- **The pencil matrix is `q^{min(i,j)} s_{|i−j|}`** when the roots are stable under `α ↦ q/α`. -/
theorem pencilMat_eq_toeplitz {q : ℝ} {R : Multiset ℂ} (h0 : (0 : ℂ) ∉ R)
    (hR : R.map (fun α ↦ (q : ℂ) / α) = R) (i j : ℕ) :
    pencilMat q R i j = (q : ℂ) ^ min i j * rootPowerSum R (Nat.dist i j) := by
  have hterm : ∀ α ∈ R, α ^ i * starRingEnd ℂ (circInv q α) ^ j = α ^ i * ((q : ℂ) / α) ^ j :=
    fun α _ ↦ by rw [conj_circInv]
  rw [pencilMat, Multiset.map_congr rfl hterm, rootPowerSum, ← Multiset.sum_map_mul_left]
  rcases le_total j i with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hd : Nat.dist (j + k) j = k := by simp [Nat.dist]
    rw [min_eq_right h, hd]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun α hα ↦ ?_)
    have hα : α ≠ 0 := fun e ↦ h0 (e ▸ hα)
    have e : α ^ j * α⁻¹ ^ j = 1 := by rw [← mul_pow, mul_inv_cancel₀ hα, one_pow]
    rw [div_eq_mul_inv, mul_pow, pow_add]
    linear_combination (α ^ k * (q : ℂ) ^ j) * e
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hd : Nat.dist i (i + k) = k := by simp [Nat.dist]
    rw [min_eq_left h, hd]
    have e1 : ∀ α ∈ R, α ^ i * ((q : ℂ) / α) ^ (i + k) = (q : ℂ) ^ i * ((q : ℂ) / α) ^ k := by
      intro α hα
      have hα : α ≠ 0 := fun e ↦ h0 (e ▸ hα)
      have e : α ^ i * α⁻¹ ^ i = 1 := by rw [← mul_pow, mul_inv_cancel₀ hα, one_pow]
      rw [pow_add, div_eq_mul_inv, mul_pow]
      linear_combination ((q : ℂ) ^ i * ((q : ℂ) * α⁻¹) ^ k) * e
    rw [Multiset.map_congr rfl e1, Multiset.sum_map_mul_left, Multiset.sum_map_mul_left]
    congr 1
    conv_rhs => rw [← hR, Multiset.map_map]
    rfl

/-- On the circle the pencil is `Σ |f(α)|²`, for polynomials of every degree. -/
theorem pencilForm_re_nonneg_of_normSq {q : ℝ} {R : Multiset ℂ} (h0 : (0 : ℂ) ∉ R)
    (hrh : ∀ α ∈ R, normSq α = q) (f : ℂ[X]) : 0 ≤ (pencilForm q R f).re := by
  have : pencilForm q R f = ((R.map fun α ↦ (normSq (f.eval α) : ℂ)).sum) := by
    rw [pencilForm]
    congr 1
    refine Multiset.map_congr rfl fun α hα ↦ ?_
    have hα0 : α ≠ 0 := fun h ↦ h0 (h ▸ hα)
    rw [(circInv_eq_self_iff hα0).mpr (hrh α hα), mul_conj]
  have e : (R.map fun α ↦ (normSq (f.eval α) : ℂ)).sum =
      (((R.map fun α ↦ normSq (f.eval α)).sum : ℝ) : ℂ) := by
    have := map_multiset_sum Complex.ofRealHom (R.map fun α ↦ normSq (f.eval α))
    rw [Multiset.map_map] at this
    exact this.symm
  rw [this, e, Complex.ofReal_re]
  exact Multiset.sum_nonneg fun x hx ↦ by
    obtain ⟨α, _, rfl⟩ := Multiset.mem_map.mp hx
    exact normSq_nonneg _

/-! ### The ghost components of `y_p` are point counts, at every prime -/

section Counts

variable (E : WeierstrassCurve ℤ)

/-- **`w_k(y_p) = pᵏ + 1 − #(E mod p)(𝔽_{pᵏ})` at every prime and every `k ≥ 1`.** -/
theorem ghost_ofSeries_modelPoly (p : ℕ) [hp : Fact p.Prime] {k : ℕ} (hk : k ≠ 0) :
    ghostPolynomial k (S73.LambdaWitt.ofSeries (modelPoly E p)).coeff =
      (p : ℤ) ^ k + 1 -
        (((E.map (Int.castRingHom (ZMod p))).baseChange (GaloisField p k)).pointCount : ℤ) := by
  have h := logDeriv_hasseWeilZeta_pow E p hk
  rw [hasseWeilZeta, logDeriv_arithmeticZeta_apply _ hp.out hk] at h
  change ghostPolynomial k (modelWitt E p).coeff = _ at h
  have hg : ∀ z : BigWittVector ⊤ ℤ,
      ghostPolynomial k z.coeff = PowerSeries.coeff k (ghostSeries z.coeff) := fun z ↦ by
    rw [ghostSeries, PowerSeries.coeff_mk, ite_eq_right hk]
  rw [hg] at h ⊢
  rw [modelWitt, sub_eq_add_neg, ghostSeries_add, ghostSeries_add, ghostSeries_neg, map_add,
    map_add, map_neg, coeff_ghostSeries_teichmuller _ hk, coeff_ghostSeries_teichmuller _ hk,
    one_pow] at h
  linarith

/-- **Over `ℂ` the ghost components of `y_p` are `αᵏ + βᵏ`**, the power sums of the roots of
`X² − a_pX + δ_p`. -/
theorem ghost_modelPoly_eq_pow_add_pow (p : ℕ) {α β : ℂ} (hs : α + β = modelTrace E p)
    (hm : α * β = modelDet E p) {k : ℕ} (hk : k ≠ 0) :
    ((ghostPolynomial k (S73.LambdaWitt.ofSeries (modelPoly E p)).coeff : ℤ) : ℂ) =
      α ^ k + β ^ k := by
  set y := S73.LambdaWitt.ofSeries (modelPoly E p)
  have hy : BigWittVector.map (Int.castRingHom ℂ) y = teichmuller α + teichmuller β := by
    refine wittSeries_injective ?_
    rw [wittSeries_add, wittSeries_teichmuller, wittSeries_teichmuller]
    change wittSeries ((Int.castRingHom ℂ) ∘ y.coeff) = _
    rw [← wittSeries_map, wittSeries_ofSeries_modelPoly, modelPoly, heckePoly]
    simp only [map_add, map_sub, map_one, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C,
      Int.coe_castRingHom]
    rw [← hs, ← hm]
    simp only [map_add, map_mul]
    ring
  have hc : ((ghostPolynomial k y.coeff : ℤ) : ℂ) =
      ghostPolynomial k (BigWittVector.map (Int.castRingHom ℂ) y).coeff := by
    rw [← eq_intCast (Int.castRingHom ℂ), map_ghostPolynomial]
    rfl
  rw [hc, hy]
  have h := congrArg (PowerSeries.coeff k) (ghostSeries_add (teichmuller α) (teichmuller β))
  rw [map_add, coeff_ghostSeries_teichmuller _ hk, coeff_ghostSeries_teichmuller _ hk,
    ghostSeries, PowerSeries.coeff_mk, ite_eq_right hk] at h
  exact h

end Counts

/-! ### Weil's criterion over `𝔽_p` in point counts -/

section Criterion

variable (E : WeierstrassCurve ℤ)

/-- The Toeplitz form of point counts at `p`: `T_ij = p^{min(i,j)} t_{|i−j|}`, with `t₀ = 2` and
`t_d = p^d + 1 − #(E mod p)(𝔽_{p^d})`. -/
noncomputable def countToeplitz (p : ℕ) [Fact p.Prime] (i j : ℕ) : ℂ :=
  (p : ℂ) ^ min i j *
    if Nat.dist i j = 0 then 2 else
      (((p : ℤ) ^ Nat.dist i j + 1 -
        (((E.map (Int.castRingHom (ZMod p))).baseChange
          (GaloisField p (Nat.dist i j))).pointCount : ℤ) : ℤ) : ℂ)

/-- A pair of complex numbers with sum `a` and product `b`. -/
theorem exists_add_mul_eq_of_complex (a b : ℂ) : ∃ α β : ℂ, α + β = a ∧ α * β = b := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 - 4 * b) two_pos
  exact ⟨(a + s) / 2, (a - s) / 2, by ring, by linear_combination (-1 / 4 : ℂ) * hs⟩

variable {E}

/-- At a good prime the pencil of `{α, β}` is the Toeplitz form of point counts. -/
theorem pencilMat_eq_countToeplitz {p : ℕ} [Fact p.Prime] (h : ¬ (p : ℤ) ∣ E.Δ) {α β : ℂ}
    (hs : α + β = modelTrace E p) (hm : α * β = p) (i j : ℕ) :
    pencilMat p {α, β} i j = countToeplitz E p i j := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hα : α ≠ 0 := by rintro rfl; simp at hm; exact hp0 hm.symm
  have hβ : β ≠ 0 := by rintro rfl; simp at hm; exact hp0 hm.symm
  have h0 : (0 : ℂ) ∉ ({α, β} : Multiset ℂ) := by simp [hα.symm, hβ.symm]
  have hR : ({α, β} : Multiset ℂ).map (fun z ↦ ((p : ℝ) : ℂ) / z) = {α, β} := by
    have e1 : ((p : ℝ) : ℂ) / α = β := by push_cast; field_simp; linear_combination -hm
    have e2 : ((p : ℝ) : ℂ) / β = α := by push_cast; field_simp; linear_combination -hm
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, e1, e2]
    exact Multiset.pair_comm β α
  rw [pencilMat_eq_toeplitz h0 hR, countToeplitz, Complex.ofReal_natCast]
  congr 1
  split_ifs with hd
  · simp [rootPowerSum, hd]
    norm_num
  · have hm' : α * β = modelDet E p := by simp [modelDet, h, hm]
    rw [← ghost_ofSeries_modelPoly E p hd, ghost_modelPoly_eq_pow_add_pow E p hs hm' hd]
    simp [rootPowerSum]

/-- **Weil's criterion over `𝔽_p`, in point counts.** At a good prime, with `α, β` the Frobenius
roots, the Toeplitz form `Σ_{i,j<n} cᵢ c̄ⱼ T_ij` has non-negative real part for every `n` and
every `c` iff `|α|² = |β|² = p`. -/
theorem weil_countToeplitz_nonneg_iff {p : ℕ} [Fact p.Prime] (h : ¬ (p : ℤ) ∣ E.Δ) {α β : ℂ}
    (hs : α + β = modelTrace E p) (hm : α * β = p) :
    (∀ (n : ℕ) (c : ℕ → ℂ), 0 ≤ (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        c i * starRingEnd ℂ (c j) * countToeplitz E p i j).re) ↔
      normSq α = p ∧ normSq β = p := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hα : α ≠ 0 := by rintro rfl; simp at hm; exact hp0 hm.symm
  have hβ : β ≠ 0 := by rintro rfl; simp at hm; exact hp0 hm.symm
  have h0 : (0 : ℂ) ∉ ({α, β} : Multiset ℂ) := by simp [hα.symm, hβ.symm]
  have hsum : ∀ (n : ℕ) (c : ℕ → ℂ), pencilForm p {α, β} (∑ i ∈ Finset.range n, C (c i) * X ^ i) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, c i * starRingEnd ℂ (c j) *
        countToeplitz E p i j := fun n c ↦ by
    rw [pencilForm_eq_sum]
    simp only [pencilMat_eq_countToeplitz h hs hm]
  constructor
  · intro hpos
    -- `{α, β}` is stable under `z ↦ p / z̄`: `p / ᾱ = β̄`, a root of the real quadratic
    have hroot : ∀ z : ℂ, z ^ 2 - (modelTrace E p : ℂ) * z + p = 0 → z = α ∨ z = β := by
      intro z hz
      have : (z - α) * (z - β) = 0 := by rw [← hs, ← hm] at hz; linear_combination hz
      rcases mul_eq_zero.mp this with h1 | h1
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (sub_eq_zero.mp h1)
    have hconj : ∀ z, z ^ 2 - (modelTrace E p : ℂ) * z + p = 0 →
        starRingEnd ℂ z ^ 2 - (modelTrace E p : ℂ) * starRingEnd ℂ z + p = 0 := by
      intro z hz
      have := congrArg (starRingEnd ℂ) hz
      simpa using this
    have hαr : α ^ 2 - (modelTrace E p : ℂ) * α + p = 0 := by
      rw [← hs, ← hm]; ring
    have hβr : β ^ 2 - (modelTrace E p : ℂ) * β + p = 0 := by
      rw [← hs, ← hm]; ring
    have hR : ∀ z ∈ ({α, β} : Multiset ℂ), circInv p z ∈ ({α, β} : Multiset ℂ) := by
      intro z hz
      have hzr : z ^ 2 - (modelTrace E p : ℂ) * z + p = 0 := by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hαr
        · exact hβr
      have hz0 : z ≠ 0 := by rintro rfl; simp at hzr; exact (Fact.out : p.Prime).ne_zero hzr
      -- `p / z̄` is a root: it is the conjugate of the other root `p / z`
      have hw : circInv p z ^ 2 - (modelTrace E p : ℂ) * circInv p z + p = 0 := by
        have hc := hconj z hzr
        have hz0' : starRingEnd ℂ z ≠ 0 := by simpa using hz0
        rw [circInv, Complex.ofReal_natCast]
        field_simp
        linear_combination (p : ℂ) * hc
      rcases hroot _ hw with e | e <;> simp [e]
    refine ((rh_iff_pencil_nonneg (q := p) (by exact_mod_cast (Fact.out : p.Prime).pos)
      {α, β} h0 hR).mp fun f hf ↦ ?_) |> fun H ↦ ⟨H α (by simp), H β (by simp)⟩
    have hcard : ({α, β} : Multiset ℂ).card = 2 := by simp
    rw [hcard] at hf
    have hnat : f.natDegree < 2 := by
      rcases eq_or_ne f 0 with rfl | hf0
      · simp
      · exact (natDegree_lt_iff_degree_lt hf0).mpr (by exact_mod_cast hf)
    have hf' : f = ∑ i ∈ Finset.range 2, C (f.coeff i) * X ^ i := by
      conv_lhs => rw [as_sum_range' f 2 hnat]
      simp only [C_mul_X_pow_eq_monomial]
    rw [hf', hsum]
    exact hpos 2 _
  · rintro ⟨h1, h2⟩ n c
    rw [← hsum]
    refine pencilForm_re_nonneg_of_normSq h0 (fun z hz ↦ ?_) _
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact h1
    · exact h2

variable (E) in
/-- **The Toeplitz form of point counts is positive semidefinite at every good prime**: Weil's
quadratic form over `𝔽_p` is positive, by the Hasse bound. -/
theorem countToeplitz_nonneg {p : ℕ} [Fact p.Prime] (h : ¬ (p : ℤ) ∣ E.Δ) (n : ℕ)
    (c : ℕ → ℂ) :
    0 ≤ (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        c i * starRingEnd ℂ (c j) * countToeplitz E p i j).re := by
  obtain ⟨α, β, hs, hm⟩ := exists_add_mul_eq_of_complex (modelTrace E p : ℂ) (p : ℂ)
  have := isElliptic_map_of_not_dvd E h
  have hr : ∀ z, z = α ∨ z = β →
      z ^ 2 - ((E.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) * z +
        (Nat.card (ZMod p) : ℂ) = 0 := by
    rintro z (rfl | rfl) <;> rw [Nat.card_zmod, ← modelTrace_eq, ← hs, ← hm] <;> ring
  refine (weil_countToeplitz_nonneg_iff h hs hm).mpr ⟨?_, ?_⟩ n c
  · have := frobenius_rh _ α (hr α (Or.inl rfl))
    rwa [Nat.card_zmod] at this
  · have := frobenius_rh _ β (hr β (Or.inr rfl))
    rwa [Nat.card_zmod] at this

end Criterion

end TauTrack.S75
