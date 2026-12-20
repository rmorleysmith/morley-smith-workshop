module

public import TauTrack.Hub.HasseWeilZeta
public import TauCeti.AlgebraicGeometry.EllipticCurve.SingularPointCount

/-!
# S75: the singular fibres of `ζ(E, s)` over every finite extension

At a prime `p ∣ Δ` the fibre `E mod p` of an integral Weierstrass equation is a singular cubic.
Over a finite field `F` with `q` elements TauCeti counts it (`SingularPointCount.lean`): with the
singular point moved to the origin the slopes `t = y/x` parametrise the other points, so the cubic
has `q + 2 − r` points, `r` the number of rational roots of the tangent quadratic, and its trace
`q + 1 − #` is `1` at a split node, `−1` at a nonsplit node and `0` at a cusp.

This file follows the count up the tower `𝔽_q ⊂ 𝔽_{qⁿ}`.

* `splits_map_iff_two_dvd_finrank`: a quadratic with no root in `K` splits over a finite
  extension `L` iff `2 ∣ [L : K]` (Irreducible quadratics of `K[X]` split in the field of `q²`
  elements, which sits inside `L` exactly when `2 ∣ [L : K]`).
* `frobeniusTrace_baseChange_of_Δ_eq_zero`: **the trace of a singular cubic over an extension of
  degree `n` is `a_qⁿ`.** A split node stays split, a cusp stays a cusp, a nonsplit node splits
  exactly over the even-degree extensions: `1ⁿ`, `0ⁿ`, `(−1)ⁿ`.
* `logDeriv_hasseWeilZeta_of_dvd`: at a bad prime, `(ζ_E⁻¹ ⋆ D_{v_p} ζ_E)(pⁿ) = #(E mod p)(𝔽_{pⁿ})`
  for every `n ≥ 1`, the singular point counted. With `Hub.logDeriv_hasseWeilZeta` (good primes)
  this gives `logDeriv_hasseWeilZeta_pow`: **`ζ(E, s)` of S75's T1 is the zeta function of the
  projective Weierstrass scheme over `ℤ` at every prime and every `n`**,
  `ζ(E, s) = ∏_p exp(Σ_n #(E mod p)(𝔽_{pⁿ}) p^{−ns}/n)`.
* Instances: `y² = x³ − x` at `2` and `y² + y = x³` at `3` are cusps, with `2ⁿ + 1` and `3ⁿ + 1`
  points over `𝔽_{2ⁿ}`, `𝔽_{3ⁿ}`; `11a2` at `11` is a split node with `11ⁿ` points over `𝔽_{11ⁿ}`.

Classical: the group of nonsingular points of a singular cubic and the Euler factors
`1 − a_p p^{−s}` at multiplicative and additive reduction (Silverman, *AEC* III.2.5 and VII.5); the
count over `𝔽_q` is TauCeti's. S75, point 3 of `docs/ZETA-TATE-CONSOLIDATION.md` §8.
-/

@[expose] public section

open Polynomial ArithmeticFunction TauCeti TauCeti.BigWitt TauTrack TauTrack.CauchyDirichlet
open TauTrack.Hub WeierstrassCurve

namespace TauTrack.S75

/-! ### Quadratics up a tower of finite fields -/

section Quadratic

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **A quadratic with no root in `K` splits over a finite extension `L` iff `2 ∣ [L : K]`.** -/
theorem splits_map_iff_two_dvd_finrank [Finite L] {f : K[X]} (hdeg : f.natDegree = 2)
    (hs : ¬ f.Splits) : (f.map (algebraMap K L)).Splits ↔ 2 ∣ Module.finrank K L := by
  have hroot : ∀ x, ¬ IsRoot f x := fun x hx ↦ hs (Splits.of_natDegree_eq_two hdeg hx)
  have hirr : Irreducible f :=
    irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) hroot
  refine ⟨fun h ↦ hdeg ▸ Polynomial.Irreducible.natDegree_dvd_finrank hirr h, fun h ↦ ?_⟩
  have : Fact (Irreducible f) := ⟨hirr⟩
  have h2 : Module.finrank K (AdjoinRoot f) = 2 :=
    ((AdjoinRoot.powerBasis hirr.ne_zero).finrank.trans
      (AdjoinRoot.powerBasis_dim hirr.ne_zero)).trans hdeg
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := K) (K := AdjoinRoot f)
    (L := L) (h2 ▸ h)
  refine Splits.of_natDegree_eq_two (x := φ (AdjoinRoot.root f)) ?_ ?_
  · rw [natDegree_map, hdeg]
  · rw [eval_map_algebraMap]
    exact AdjoinRoot.aeval_algHom_eq_zero f φ

end Quadratic

/-! ### The trace of a singular cubic over `𝔽_{qⁿ}` -/

section Trace

variable {F L : Type*} [Field F] [Finite F] [Field L] [Algebra F L] [Finite L]
  (W : WeierstrassCurve F)

omit [Finite F] in
/-- With `c₄ ≠ 0` the node polynomial is a genuine quadratic. -/
theorem natDegree_nodePolynomial (hc : W.c₄ ≠ 0) : W.nodePolynomial.natDegree = 2 := by
  have h := W.nodePolynomial_map_eq_quadratic (RingHom.id F)
  rw [Polynomial.map_id] at h
  rw [h]
  exact natDegree_quadratic hc

/-- **The trace of a singular cubic over an extension of degree `n` is `a_qⁿ`**: `1` at a split
node, `(−1)ⁿ` at a nonsplit node, `0` at a cusp. -/
theorem frobeniusTrace_baseChange_of_Δ_eq_zero (hΔ : W.Δ = 0) :
    (W.baseChange L).frobeniusTrace = W.frobeniusTrace ^ Module.finrank F L := by
  have hn : Module.finrank F L ≠ 0 := (Module.finrank_pos (R := F) (M := L)).ne'
  have hΔL : (W.baseChange L).Δ = 0 := by
    change (W.map (algebraMap F L)).Δ = 0
    rw [map_Δ, hΔ, _root_.map_zero]
  have hcL : (W.baseChange L).c₄ = algebraMap F L W.c₄ := map_c₄ _ _
  have hnL : (W.baseChange L).nodePolynomial = W.nodePolynomial.map (algebraMap F L) :=
    map_nodePolynomial _ _
  by_cases hc : W.c₄ = 0
  · rw [W.frobeniusTrace_eq_zero_of_c₄_eq_zero hΔ hc,
      (W.baseChange L).frobeniusTrace_eq_zero_of_c₄_eq_zero hΔL (by rw [hcL, hc, _root_.map_zero]),
      zero_pow hn]
  have hcL' : (W.baseChange L).c₄ ≠ 0 := by
    rw [hcL]
    exact (map_ne_zero_iff _ (algebraMap F L).injective).mpr hc
  by_cases hs : W.nodePolynomial.Splits
  · rw [W.frobeniusTrace_eq_one_of_splits hΔ hc hs, one_pow]
    exact (W.baseChange L).frobeniusTrace_eq_one_of_splits hΔL hcL' (by rw [hnL]; exact hs.map _)
  have hiff := splits_map_iff_two_dvd_finrank (L := L) (natDegree_nodePolynomial W hc) hs
  rw [W.frobeniusTrace_eq_neg_one_of_not_splits hΔ hs]
  rcases Nat.even_or_odd (Module.finrank F L) with he | ho
  · rw [he.neg_one_pow]
    exact (W.baseChange L).frobeniusTrace_eq_one_of_splits hΔL hcL'
      (by rw [hnL]; exact hiff.mpr he.two_dvd)
  · rw [ho.neg_one_pow]
    refine (W.baseChange L).frobeniusTrace_eq_neg_one_of_not_splits hΔL ?_
    rw [hnL, hiff]
    exact fun h ↦ Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr h)

end Trace

/-! ### The Hasse–Weil zeta function at a bad prime -/

section HasseWeil

variable (E : WeierstrassCurve ℤ)

/-- At a bad prime the local Witt vector is `[1] + [p] − [a_p]`. -/
theorem modelWitt_of_dvd {p : ℕ} (h : (p : ℤ) ∣ E.Δ) :
    modelWitt E p = teichmuller 1 + teichmuller (p : ℤ) - teichmuller (modelTrace E p) := by
  have hy : S73.LambdaWitt.ofSeries (modelPoly E p) = teichmuller (modelTrace E p) := by
    refine wittSeries_injective ?_
    rw [wittSeries_ofSeries_modelPoly, wittSeries_teichmuller]
    simp [modelPoly, modelDet, h, heckePoly]
  rw [modelWitt, hy]

theorem map_Δ_eq_zero_of_dvd {p : ℕ} (h : (p : ℤ) ∣ E.Δ) :
    (E.map (Int.castRingHom (ZMod p))).Δ = 0 := by
  rw [map_Δ, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact h

/-- **The singular fibre over `𝔽_{pⁿ}`**: at a bad prime the reduction has
`pⁿ + 1 − a_pⁿ` points over `𝔽_{pⁿ}`, the singular point counted. -/
theorem pointCount_baseChange_of_dvd {p : ℕ} [Fact p.Prime] (h : (p : ℤ) ∣ E.Δ) {n : ℕ}
    (hn : n ≠ 0) :
    ((((E.map (Int.castRingHom (ZMod p))).baseChange (GaloisField p n)).pointCount : ℕ) : ℤ) =
      (p : ℤ) ^ n + 1 - modelTrace E p ^ n := by
  have htr := frobeniusTrace_baseChange_of_Δ_eq_zero (L := GaloisField p n) _
    (map_Δ_eq_zero_of_dvd E h)
  rw [GaloisField.finrank p hn, frobeniusTrace_def ((E.map _).baseChange _),
    GaloisField.card p n hn, ← modelTrace_eq] at htr
  push_cast at htr
  linarith

/-- **At a bad prime, `(ζ_E⁻¹ ⋆ D_{v_p} ζ_E)(pⁿ) = #(E mod p)(𝔽_{pⁿ})` for every `n ≥ 1`**, the
points of the singular projective cubic over `GaloisField p n`. -/
theorem logDeriv_hasseWeilZeta_of_dvd {p : ℕ} [hp : Fact p.Prime] (h : (p : ℤ) ∣ E.Δ) {n : ℕ}
    (hn : n ≠ 0) :
    (arithmeticZeta (-modelWittFamily E) * valDerivation p (hasseWeilZeta E)) (p ^ n) =
      (((E.map (Int.castRingHom (ZMod p))).baseChange (GaloisField p n)).pointCount : ℤ) := by
  rw [hasseWeilZeta, logDeriv_arithmeticZeta_apply _ hp.out hn]
  change ghostPolynomial n (modelWitt E p).coeff = _
  have hg : ∀ z : BigWittVector ⊤ ℤ,
      ghostPolynomial n z.coeff = PowerSeries.coeff n (ghostSeries z.coeff) := fun z ↦ by
    rw [ghostSeries, PowerSeries.coeff_mk, ite_eq_right hn]
  rw [hg, modelWitt_of_dvd E h, sub_eq_add_neg, ghostSeries_add, ghostSeries_add, ghostSeries_neg,
    map_add, map_add, map_neg, coeff_ghostSeries_teichmuller _ hn,
    coeff_ghostSeries_teichmuller _ hn, coeff_ghostSeries_teichmuller _ hn,
    pointCount_baseChange_of_dvd E h hn]
  ring

/-- **`ζ(E, s)` is the zeta function of the integral model at every prime and every `n ≥ 1`**:
`(ζ_E⁻¹ ⋆ D_{v_p} ζ_E)(pⁿ) = #(E mod p)(𝔽_{pⁿ})`, good or bad reduction. -/
theorem logDeriv_hasseWeilZeta_pow (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    (arithmeticZeta (-modelWittFamily E) * valDerivation p (hasseWeilZeta E)) (p ^ n) =
      (((E.map (Int.castRingHom (ZMod p))).baseChange (GaloisField p n)).pointCount : ℤ) := by
  by_cases h : (p : ℤ) ∣ E.Δ
  · exact logDeriv_hasseWeilZeta_of_dvd E h hn
  · exact logDeriv_hasseWeilZeta E h hn

end HasseWeil

/-! ### Instances: two cusps and a split node -/

section Instances

/-- A cusp at `p` (`p ∣ Δ`, `p ∣ c₄`) has `pⁿ + 1` points over `𝔽_{pⁿ}`. -/
theorem pointCount_baseChange_of_cusp (E : WeierstrassCurve ℤ) {p : ℕ} [Fact p.Prime]
    (h : (p : ℤ) ∣ E.Δ) (hc : (p : ℤ) ∣ E.c₄) {n : ℕ} (hn : n ≠ 0) :
    ((E.map (Int.castRingHom (ZMod p))).baseChange (GaloisField p n)).pointCount = p ^ n + 1 := by
  have hc' : (E.map (Int.castRingHom (ZMod p))).c₄ = 0 := by
    rw [map_c₄, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hc
  have ht : modelTrace E p = 0 := by
    rw [modelTrace_eq]
    exact frobeniusTrace_eq_zero_of_c₄_eq_zero _ (map_Δ_eq_zero_of_dvd E h) hc'
  have := pointCount_baseChange_of_dvd E h hn
  rw [ht, zero_pow hn, sub_zero] at this
  exact_mod_cast this

/-- **`y² = x³ − x` at `2`** (Cremona 32a2): a cusp, `2ⁿ + 1` points over `𝔽_{2ⁿ}`. -/
theorem pointCount_curve32Int_two {n : ℕ} (hn : n ≠ 0) :
    ((S56.curve32Int.map (Int.castRingHom (ZMod 2))).baseChange (GaloisField 2 n)).pointCount =
      2 ^ n + 1 :=
  pointCount_baseChange_of_cusp _ (by rw [S56.Δ_curve32Int]; norm_num)
    (by norm_num [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]) hn

/-- **`y² + y = x³` at `3`** (Cremona 27a3): a cusp, `3ⁿ + 1` points over `𝔽_{3ⁿ}`. -/
theorem pointCount_curve27a3_three {n : ℕ} (hn : n ≠ 0) :
    ((S52.curve27a3.map (Int.castRingHom (ZMod 3))).baseChange (GaloisField 3 n)).pointCount =
      3 ^ n + 1 :=
  pointCount_baseChange_of_cusp _ (by rw [S56.Δ_curve27a3]; norm_num)
    (by norm_num [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]) hn

/-- **`11a2` at `11`** (Cremona 11a1): a split node, `11ⁿ` points over `𝔽_{11ⁿ}`. -/
theorem pointCount_curve11a2_eleven {n : ℕ} (hn : n ≠ 0) :
    ((WorkedExamples.curve11a2.map (Int.castRingHom (ZMod 11))).baseChange
      (GaloisField 11 n)).pointCount = 11 ^ n := by
  have h11 : ((11 : ℕ) : ℤ) ∣ WorkedExamples.curve11a2.Δ := by
    rw [WorkedExamples.Δ_curve11a2]
    norm_num
  have ht : modelTrace WorkedExamples.curve11a2 11 = 1 := by
    rw [modelTrace_eq]
    exact S56.frobeniusTrace_curve11a2_eleven
  have := pointCount_baseChange_of_dvd WorkedExamples.curve11a2 h11 hn
  rw [ht, one_pow, add_sub_cancel_right] at this
  exact_mod_cast this

end Instances

end TauTrack.S75
