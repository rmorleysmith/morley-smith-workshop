module

public import TauTrack.Index11.Rank
public import TauTrack.S51.RankLower
public import TauTrack.S48.Torsion11
public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension

/-!
# The Heegner point of 11a1 over `ℚ(√−7)` is not divisible by 3 (and `p = 7` over `ℚ(√−2)`)

Kolyvagin's hypothesis (h5) of `docs/CS-KOLYVAGIN-K1.md` at `p = 3`, for `E = 11a1`,
`K = ℚ(ω)`, `ω² = ω − 2`, and the Heegner point `y_K = (ω, 4ω − 4)`:

* `heegnerPoint_ne_three_nsmul_add`: **`y_K ∉ 3E(K) + E(K)_tors`**;
  `heegnerPoint_not_mem_three_nsmul`: `y_K ∉ 3E(K)`.
* `heegnerPoint_ne_nsmul_add_of`: for any `p`, (h5) follows from `(36, −484) ∉ pE^{(−7)}(ℚ)`.
  `MorePrimes.lean` applies it at `p = 13, 17, 19`.
* `exists_bcK_eq_of_isOfFinAddOrder`: **torsion of `E(K)` is rational**, and
  `eq_zero_of_nsmul_eq_zero`: **`E(K)[n] = 0` for `n` prime to 5** (so `E(K)[p] = 0` for K1's `p`).

The proof is finite and exact.
* *Minus part* (`twistEquiv_heegnerPoint_sub`): `ψ(y_K − σy_K) = (36, −484)` on `E^{(−7)}`, the
  negative of S48's twist point.
* *Descent*: if `y_K = 3Q + T`, then `(36, −484) = 3R′ + T′` in `E^{(−7)}(ℚ)`, with `T′` torsion.
* *Torsion*: `E^{(−7)}(ℚ)` is torsion-free (`torsion_twistModel_neg7_eq_bot`; `#E^{(−7)}(𝔽₃) = 3`,
  `#E^{(−7)}(𝔽₅) = 7`, S51's two-prime certificate).
* *Reduction* (`nsmul_ne_some_of_card`): if `#E(𝔽_ℓ) = p·m` and the reduction of an integral point
  is not killed by `m`, the point is not in `pE(ℚ)`. At `ℓ = 3`, `#E^{(−7)}(𝔽₃) = 3` and
  `(36, −484) ≡ (0, 2) ≠ 0`.

The same argument at `p = 7` uses `K = ℚ(√−2)` and S48's point `(−3 + √−2, 3 + 3√−2)`:
`ψ(y − σy) = (−28, 968)` and `#E^{(−8)}(𝔽₅) = 7` (`heegnerPointNeg8_ne_seven_nsmul_add`). That this
point is the Heegner point of discriminant `−8` (the image of `τ = (−3 + √−2)/11`) is not proved
here. The hypotheses are met by Mathlib's `QuadraticAlgebra ℚ (−2) 1` and
`QuadraticAlgebra ℚ (−2) 0` (section `Concrete`).

Witness: `ψ(y − σy)` and the point counts by exact arithmetic in `ℚ[s]` and over `𝔽_ℓ`
(`~/Math/.venv/bin/python`, 8 Dec 2026).

S79 stage K3, lane A (`docs/CS-K3-INDEX-11.md`).
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti.WorkedExamples TauTrack.S48
open IsDedekindDomain IsLocalRing

namespace TauTrack.Index11

/-! ### Reduction obstruction to `p`-divisibility -/

/-- Along `ZMod p → k`, a multiple of a point over `ZMod p` vanishes as soon as the multiple of its
image does. -/
private theorem nsmul_some_eq_zero_of_castHom {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [DecidableEq k] [CharP k p] {W₀ : WeierstrassCurve (ZMod p)} {V : WeierstrassCurve k}
    (hV : V = W₀.map (ZMod.castHom dvd_rfl k)) {x y : k} (hn : V.toAffine.Nonsingular x y)
    {x₀ y₀ : ZMod p} (hn₀ : W₀.toAffine.Nonsingular x₀ y₀)
    (hx : x = ZMod.castHom dvd_rfl k x₀) (hy : y = ZMod.castHom dvd_rfl k y₀) (m : ℕ)
    (h : m • (Point.some _ _ hn : V.toAffine.Point) = 0) :
    m • (Point.some _ _ hn₀ : W₀.toAffine.Point) = 0 := by
  subst hV hx hy
  apply Point.mapAlong_injective (ZMod.castHom dvd_rfl k) (RingHom.injective _)
  rw [← natCast_zsmul, Point.mapAlong_zsmul, natCast_zsmul, Point.mapAlong_some,
    Point.mapAlong_zero]
  exact h

/-- **A reduction certificate against `p`-divisibility.** Let `E` be a Weierstrass curve over `ℤ`,
`ℓ` a prime of good reduction with `#E(𝔽_ℓ) = p·m`, and `R₀ = (X, Y)` an integral point whose
reduction is not killed by `m`. Then `R₀ ∉ pE(ℚ)`. -/
theorem nsmul_ne_some_of_card (E : WeierstrassCurve ℤ) (ℓ : ℕ) [Fact ℓ.Prime]
    (hΔ : ¬(ℓ : ℤ) ∣ E.Δ) {X Y : ℤ} (h : (E.baseChange ℚ).toAffine.Nonsingular (X : ℚ) (Y : ℚ))
    (h₀ : (E.map (Int.castRingHom (ZMod ℓ))).toAffine.Nonsingular (X : ZMod ℓ) (Y : ZMod ℓ))
    {p m : ℕ} (hcard : Nat.card (E.map (Int.castRingHom (ZMod ℓ))).toAffine.Point = p * m)
    (hm : m • (Point.some _ _ h₀) ≠ 0) (R : (E.baseChange ℚ).toAffine.Point) :
    p • R ≠ Point.some _ _ h := by
  classical
  intro hR
  let v : HeightOneSpectrum ℤ := HeightOneSpectrum.ofPrime
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp (Fact.out : ℓ.Prime)))
  have hv : v.asIdeal = Ideal.span {(ℓ : ℤ)} := rfl
  have hp : (ℓ : ℤ) ∈ v.asIdeal := hv ▸ Ideal.mem_span_singleton_self _
  have := E.isElliptic_integralModel_baseChange (K := ℚ) v (by
    rw [hv, Ideal.mem_span_singleton]; exact hΔ)
  have hchar : CharP (ResidueField (v.valuation ℚ).valuationSubring) ℓ := by
    refine (CharP.charP_iff_prime_eq_zero Fact.out).mpr ?_
    rwa [← map_natCast (residue (v.valuation ℚ).valuationSubring), residue_eq_zero_iff,
      ← map_natCast (algebraMap ℤ _), v.algebraMap_mem_maximalIdeal_valuationSubring_iff]
  have hV := E.map_integralModel_baseChange_eq_map v
    (ZMod.castHom dvd_rfl (ResidueField (v.valuation ℚ).valuationSubring))
  have hval : ∀ n : ℤ, v.valuation ℚ (n : ℚ) ≤ 1 := fun n => by
    simpa using v.valuation_le_one (K := ℚ) n
  have hres : ∀ n : ℤ, residue (v.valuation ℚ).valuationSubring
      ⟨(n : ℚ), (Valuation.mem_valuationSubring_iff _ _).mpr (hval n)⟩ =
      ZMod.castHom dvd_rfl (ResidueField (v.valuation ℚ).valuationSubring) (n : ZMod ℓ) := by
    intro n
    have hn : (⟨(n : ℚ), (Valuation.mem_valuationSubring_iff _ _).mpr (hval n)⟩ :
        (v.valuation ℚ).valuationSubring) = ((n : ℤ) : (v.valuation ℚ).valuationSubring) :=
      Subtype.ext (by simp)
    rw [hn, map_intCast, map_intCast]
  have h' : ((integralModel (v.valuation ℚ).valuationSubring (E.baseChange ℚ)).map
      (residue (v.valuation ℚ).valuationSubring)).toAffine.Nonsingular
      (residue _ ⟨(X : ℚ), (Valuation.mem_valuationSubring_iff _ _).mpr (hval X)⟩)
      (residue _ ⟨(Y : ℚ), (Valuation.mem_valuationSubring_iff _ _).mpr (hval Y)⟩) := by
    rw [hV, hres, hres]
    exact (map_nonsingular _ (ZMod.castHom dvd_rfl
      (ResidueField (v.valuation ℚ).valuationSubring)).injective _ _).mpr h₀
  have hpt : Point.reductionHom (v.valuation ℚ) (Point.some _ _ h) = Point.some _ _ h' :=
    Point.reductionHom_some_of_valuation_le_one _ h (hval X) h'
  have hred := congrArg (Point.reductionHom (v.valuation ℚ)) hR
  rw [map_nsmul, hpt] at hred
  have hkill := E.card_nsmul_reductionHom_baseChange_eq_zero v ℓ hv R
  rw [hcard] at hkill
  have hm' : m • (Point.some _ _ h' : ((integralModel (v.valuation ℚ).valuationSubring
      (E.baseChange ℚ)).map (residue (v.valuation ℚ).valuationSubring)).toAffine.Point) = 0 := by
    rw [← hred, smul_smul, mul_comm, hkill]
  exact hm (nsmul_some_eq_zero_of_castHom hV h' h₀ (hres X) (hres Y) m hm')

/-! ### Point counts over `𝔽_ℓ` -/

/-- Over `ZMod ℓ`, the number of points of an elliptic curve, as a finite count. -/
theorem card_point_zmod {ℓ : ℕ} [Fact ℓ.Prime] (W : WeierstrassCurve (ZMod ℓ)) [W.IsElliptic] :
    Nat.card W.toAffine.Point = Fintype.card {xy : ZMod ℓ × ZMod ℓ // xy.2 ^ 2 +
      W.a₁ * xy.1 * xy.2 + W.a₃ * xy.2 = xy.1 ^ 3 + W.a₂ * xy.1 ^ 2 + W.a₄ * xy.1 + W.a₆} + 1 := by
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight
      (p := fun xy : ZMod ℓ × ZMod ℓ ↦ W.toAffine.Equation xy.1 xy.2)
      fun xy ↦ Affine.equation_iff (W := W.toAffine) xy.1 xy.2),
    Nat.card_eq_fintype_card]

theorem fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem fact_prime_thirteen : Fact (Nat.Prime 13) := ⟨by norm_num⟩

attribute [local instance] fact_prime_five fact_prime_thirteen

theorem isElliptic_twistModel_neg7_zmod_three :
    ((twistModel (-7)).map (Int.castRingHom (ZMod 3))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

theorem isElliptic_twistModel_neg7_zmod_five :
    ((twistModel (-7)).map (Int.castRingHom (ZMod 5))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

theorem isElliptic_twistModel_neg8_zmod_five :
    ((twistModel (-8)).map (Int.castRingHom (ZMod 5))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

theorem isElliptic_twistModel_neg8_zmod_thirteen :
    ((twistModel (-8)).map (Int.castRingHom (ZMod 13))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

/-- `#E^{(−7)}(𝔽₃) = 3`. -/
theorem card_twistModel_neg7_zmod_three :
    Nat.card ((twistModel (-7)).map (Int.castRingHom (ZMod 3))).toAffine.Point = 3 := by
  have := isElliptic_twistModel_neg7_zmod_three
  rw [card_point_zmod]; decide +kernel

/-- `#E^{(−7)}(𝔽₅) = 7`. -/
theorem card_twistModel_neg7_zmod_five :
    Nat.card ((twistModel (-7)).map (Int.castRingHom (ZMod 5))).toAffine.Point = 7 := by
  have := isElliptic_twistModel_neg7_zmod_five
  rw [card_point_zmod]; decide +kernel

/-- `#E^{(−8)}(𝔽₅) = 7`. -/
theorem card_twistModel_neg8_zmod_five :
    Nat.card ((twistModel (-8)).map (Int.castRingHom (ZMod 5))).toAffine.Point = 7 := by
  have := isElliptic_twistModel_neg8_zmod_five
  rw [card_point_zmod]; decide +kernel

/-- `#E^{(−8)}(𝔽₁₃) = 18`. -/
theorem card_twistModel_neg8_zmod_thirteen :
    Nat.card ((twistModel (-8)).map (Int.castRingHom (ZMod 13))).toAffine.Point = 18 := by
  have := isElliptic_twistModel_neg8_zmod_thirteen
  rw [card_point_zmod]; decide +kernel

/-! ### Two point-arithmetic lemmas -/

/-- Points with equal coordinates are equal. -/
theorem some_eq_some {R : Type*} [CommRing R] {W : WeierstrassCurve R} {x y x' y' : R}
    {h : W.toAffine.Nonsingular x y} (hx : x = x') (hy : y = y') :
    (Point.some x y h : W.toAffine.Point) = Point.some x' y' (hx ▸ hy ▸ h) := by
  subst hx hy; rfl

/-- The difference of two points with distinct `x`-coordinates, given the slope `ℓ` of the line
through the first point and the negative of the second. -/
theorem some_sub_some {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F}
    {x₁ y₁ x₂ y₂ x₃ y₃ ℓ : F} (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂) (h₃ : W.toAffine.Nonsingular x₃ y₃) (hx : x₁ ≠ x₂)
    (hℓ : y₁ - W.toAffine.negY x₂ y₂ = ℓ * (x₁ - x₂)) (hx₃ : x₃ = W.toAffine.addX x₁ x₂ ℓ)
    (hy₃ : y₃ = W.toAffine.addY x₁ x₂ y₁ ℓ) :
    Point.some _ _ h₁ - Point.some _ _ h₂ = Point.some _ _ h₃ := by
  rw [sub_eq_add_neg, Point.neg_some, Point.add_of_X_ne hx, Point.some.injEq]
  have hsl : W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) = ℓ := by
    rw [Affine.slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx)]
    exact hℓ
  rw [hsl]
  exact ⟨hx₃.symm, hy₃.symm⟩

/-- Base change of a point with coordinates in `ℚ`. -/
theorem bcK_some {K : Type*} [Field K] [Algebra ℚ K] [DecidableEq K] {W : WeierstrassCurve ℚ}
    {x y : ℚ} (h : W.toAffine.Nonsingular x y) :
    ∃ h', bcK K W (.some x y h) = .some (algebraMap ℚ K x) (algebraMap ℚ K y) h' :=
  ⟨_, rfl⟩

/-! ### The Heegner point of discriminant `−7` and its minus part -/

section Neg7

variable {K : Type*} [Field K] [Algebra ℚ K] [CharZero K] [DecidableEq K]

omit [Algebra ℚ K] [CharZero K] [DecidableEq K] in
theorem sq_two_mul_sub_one {ω : K} (hω : ω ^ 2 = ω - 2) : (2 * ω - 1) ^ 2 = ((-7 : ℤ) : K) := by
  push_cast; linear_combination 4 * hω

omit [CharZero K] [DecidableEq K] in
/-- `y_K = (ω, 4ω − 4)` is a point of 11a1 over `K`. -/
theorem nonsingular_heegner_neg7 {ω : K} (hω : ω ^ 2 = ω - 2) :
    (curveK K).toAffine.Nonsingular ω (4 * ω - 4) := by
  have := LargeImage.isElliptic_curve11a2
  rw [← equation_iff_nonsingular, equation_iff]
  simp [curve11a2]
  linear_combination (16 - ω) * hω

/-- **The Heegner point** `y_K = (ω, 4ω − 4)` of 11a1 over `K = ℚ(ω)`, `ω² = ω − 2`
(S48's `P_{−7}`; the image of the CM point `τ_Q` by `TauTrack.Heegner.Level11`). -/
noncomputable def heegnerPoint {ω : K} (hω : ω ^ 2 = ω - 2) : (curveK K).toAffine.Point :=
  .some _ _ (nonsingular_heegner_neg7 hω)

/-- `(36, −484)` on the twist by `−7`. -/
theorem nonsingular_twistPoint_neg7' :
    ((twistModel (-7)).baseChange ℚ).toAffine.Nonsingular ((36 : ℤ) : ℚ) ((-484 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, twistModel, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- The rational point `(36, −484) = −(36, 484)` on the twist by `−7`. -/
def twistPointNeg7 : ((twistModel (-7)).baseChange ℚ).toAffine.Point :=
  .some _ _ nonsingular_twistPoint_neg7'

/-- **The minus part of the Heegner point**: `ψ(y_K − σy_K) = (36, −484)` on `E^{(−7)}`. -/
theorem twistEquiv_heegnerPoint_sub {ω : K} (hω : ω ^ 2 = ω - 2) (σ : K ≃ₐ[ℚ] K)
    (hσω : σ ω = 1 - ω) :
    twistEquiv (by norm_num) (sq_two_mul_sub_one hω)
        (heegnerPoint hω - Point.map σ.toAlgHom (heegnerPoint hω)) =
      bcK K _ twistPointNeg7 := by
  have hne : 2 * ω - 1 ≠ 0 := by
    intro h
    have := sq_two_mul_sub_one hω
    rw [h] at this
    norm_num at this
  have ht := sq_two_mul_sub_one hω
  have hx1 : 4 * ((-7 : ℤ) : K) * ω = -28 * ω := by push_cast; ring
  have hy1 : 4 * ((-7 : ℤ) : K) * (2 * ω - 1) * (2 * (4 * ω - 4) + 1) = 168 * ω + 700 := by
    push_cast; linear_combination (-448) * hω
  obtain ⟨h1, e1⟩ : ∃ h1, twistEquiv (by norm_num) ht (heegnerPoint hω) =
      Point.some (-28 * ω) (168 * ω + 700) h1 :=
    ⟨_, (twistEquiv_some (D := -7) (by norm_num) ht (nonsingular_heegner_neg7 hω)).trans
      (some_eq_some hx1 hy1)⟩
  have hxs : σ.toAlgHom ω = 1 - ω := by simp [hσω]
  have hys : σ.toAlgHom (4 * ω - 4) = -4 * ω := by simp [hσω, map_ofNat]; ring
  obtain ⟨hs, es⟩ : ∃ hs, Point.map σ.toAlgHom (heegnerPoint hω) =
      Point.some (W' := (curveK K).toAffine) (1 - ω) (-4 * ω) hs :=
    ⟨_, (Point.map_some _ (nonsingular_heegner_neg7 hω)).trans (some_eq_some hxs hys)⟩
  have hx2 : 4 * ((-7 : ℤ) : K) * (1 - ω) = 28 * ω - 28 := by push_cast; ring
  have hy2 : 4 * ((-7 : ℤ) : K) * (2 * ω - 1) * (2 * (-4 * ω) + 1) = 168 * ω - 868 := by
    push_cast; linear_combination 448 * hω
  obtain ⟨h2, e2⟩ : ∃ h2, twistEquiv (by norm_num) ht (Point.some (1 - ω) (-4 * ω) hs) =
      Point.some (28 * ω - 28) (168 * ω - 868) h2 :=
    ⟨_, (twistEquiv_some (D := -7) (by norm_num) ht hs).trans (some_eq_some hx2 hy2)⟩
  obtain ⟨h3, e3⟩ := bcK_some (K := K) nonsingular_twistPoint_neg7'
  rw [map_sub, e1, es, e2, twistPointNeg7, e3]
  refine some_sub_some _ _ _ ?_ (ℓ := -6) ?_ ?_ ?_
  · intro h
    exact hne (by linear_combination (-1 / 28 : K) * h)
  · simp [twistModel, Affine.negY]; ring
  · simp [twistModel, Affine.addX]; ring
  · simp [twistModel, Affine.addY, Affine.negAddY, Affine.addX, Affine.negY]; ring

theorem nonsingular_twistPoint_neg7_zmod_three :
    ((twistModel (-7)).map (Int.castRingHom (ZMod 3))).toAffine.Nonsingular ((36 : ℤ) : ZMod 3)
      ((-484 : ℤ) : ZMod 3) := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

/-- **`E^{(−7)}(ℚ)` is torsion-free**: `3·#E^{(−7)}(𝔽₃) = 9` and `5·#E^{(−7)}(𝔽₅) = 35` are
coprime (S51's two-prime certificate). -/
theorem torsion_twistModel_neg7_eq_bot :
    AddCommGroup.torsion ((twistModel (-7)).baseChange ℚ).toAffine.Point = ⊥ :=
  S51.torsion_eq_bot_of_coprime (twistModel (-7)) (p := 3) (q := 5)
    (by rw [Δ_twistModel]; norm_num) (by rw [Δ_twistModel]; norm_num)
    card_twistModel_neg7_zmod_three card_twistModel_neg7_zmod_five (by norm_num)

/-- **`(36, −484)` is not divisible by 3 in `E^{(−7)}(ℚ)`**: `#E^{(−7)}(𝔽₃) = 3` and its reduction
`(0, 2)` is not zero. -/
theorem three_nsmul_ne_twistPointNeg7 (R : ((twistModel (-7)).baseChange ℚ).toAffine.Point) :
    3 • R ≠ twistPointNeg7 :=
  nsmul_ne_some_of_card (twistModel (-7)) 3 (by rw [Δ_twistModel]; norm_num)
    nonsingular_twistPoint_neg7' nonsingular_twistPoint_neg7_zmod_three (p := 3) (m := 1)
    (by rw [card_twistModel_neg7_zmod_three]) (by rw [one_nsmul]; exact Point.some_ne_zero _) R

omit [DecidableEq K] in
/-- From `σ(2ω − 1) = −(2ω − 1)`, `σω = 1 − ω`. -/
theorem apply_omega_eq {ω : K} {σ : K ≃ₐ[ℚ] K}
    (hσt : σ (2 * ω - 1) = -(2 * ω - 1)) : σ ω = 1 - ω := by
  have h := hσt
  simp only [map_sub, map_mul, map_ofNat, map_one] at h
  linear_combination h / 2

omit [CharZero K] in
theorem not_isSquare_neg_seven : ¬IsSquare ((-7 : ℤ) : ℚ) := fun h ↦ by
  have := h.nonneg
  norm_num at this

/-- The minus part of a point of finite order is zero: it lies in the torsion-free
`E^{(−7)}(ℚ)`. -/
theorem eq_zero_of_bcK_eq_twistEquiv {t : K} (ht : t ^ 2 = ((-7 : ℤ) : K)) {σ : K ≃ₐ[ℚ] K}
    {T : (curveK K).toAffine.Point} (hT : IsOfFinAddOrder T)
    {T' : ((twistModel (-7)).baseChange ℚ).toAffine.Point}
    (hT' : bcK K _ T' = twistEquiv (by norm_num) ht (T - Affine.Point.map σ.toAlgHom T)) :
    T' = 0 := by
  have hmem : T' ∈ AddCommGroup.torsion ((twistModel (-7)).baseChange ℚ).toAffine.Point := by
    rw [AddCommGroup.mem_torsion]
    obtain ⟨n, hn, hnT⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hT
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, bcK_injective (K := K) _ ?_⟩
    rw [map_nsmul, hT', ← map_nsmul, nsmul_sub, ← map_nsmul, hnT]
    simp
  rw [torsion_twistModel_neg7_eq_bot] at hmem
  exact AddSubgroup.mem_bot.mp hmem

/-- **Torsion of `E(ℚ(√−7))` is rational**: a point of finite order is the base change of a point
of `E(ℚ)`. Its minus part vanishes, so it is `σ`-fixed. -/
theorem exists_bcK_eq_of_isOfFinAddOrder [Algebra.IsQuadraticExtension ℚ K] {ω : K}
    (hω : ω ^ 2 = ω - 2) {T : (curveK K).toAffine.Point} (hT : IsOfFinAddOrder T) :
    ∃ T₀ : (curve11a2.baseChange ℚ).toAffine.Point, bcK K _ T₀ = T := by
  have ht := sq_two_mul_sub_one hω
  obtain ⟨σ, hσ, hσt⟩ := exists_algEquiv_apply_eq_neg not_isSquare_neg_seven ht
  obtain ⟨T', hT'⟩ := exists_minus (by norm_num) ht hσ hσt T
  rw [eq_zero_of_bcK_eq_twistEquiv ht hT hT', map_zero, eq_comm,
    AddEquivClass.map_eq_zero_iff, sub_eq_zero] at hT'
  obtain ⟨T₀, hT₀⟩ := Affine.Point.exists_baseChange_eq_of_map_eq K hσ (R := T) hT'.symm
  exact ⟨T₀, hT₀⟩

/-- **`E(ℚ(√−7))[n] = 0` for `n` prime to 5.** Torsion descends to `E(ℚ)`, whose torsion has
order 5 (S48's `card_torsion_curve11a2`). -/
theorem eq_zero_of_nsmul_eq_zero [Algebra.IsQuadraticExtension ℚ K] {ω : K}
    (hω : ω ^ 2 = ω - 2) {n : ℕ} (hn : Nat.Coprime n 5) {T : (curveK K).toAffine.Point}
    (hT : n • T = 0) : T = 0 := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    norm_num at hn
  obtain ⟨T₀, rfl⟩ := exists_bcK_eq_of_isOfFinAddOrder hω
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, Nat.pos_of_ne_zero hn0, hT⟩)
  have h₀ : n • T₀ = 0 := bcK_injective (K := K) _ (by rw [map_nsmul, hT, map_zero])
  have hmem : T₀ ∈ AddCommGroup.torsion (curve11a2.baseChange ℚ).toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, Nat.pos_of_ne_zero hn0, h₀⟩)
  have h5 : 5 • T₀ = 0 := by
    have := card_nsmul_eq_zero' (G := AddCommGroup.torsion (curve11a2.baseChange ℚ).toAffine.Point)
      (x := ⟨T₀, hmem⟩)
    rw [S48.card_torsion_curve11a2] at this
    exact congrArg Subtype.val this
  have h1 : addOrderOf T₀ ∣ 1 := by
    rw [← hn.gcd_eq_one]
    exact Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h₀) (addOrderOf_dvd_of_nsmul_eq_zero h5)
  rw [Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at h1
  rw [h1, map_zero]

/-- **The Heegner point is not in `pE(K) + E(K)_tors`** as soon as `(36, −484)` is not in
`pE^{(−7)}(ℚ)`. The minus part `ψ(y_K − σy_K) = (36, −484)` of a relation `y_K = pQ + T` would be
`pR′` in the torsion-free group `E^{(−7)}(ℚ)`. -/
theorem heegnerPoint_ne_nsmul_add_of [Algebra.IsQuadraticExtension ℚ K] {ω : K}
    (hω : ω ^ 2 = ω - 2) {p : ℕ}
    (hp : ∀ R : ((twistModel (-7)).baseChange ℚ).toAffine.Point, p • R ≠ twistPointNeg7)
    (Q T : (curveK K).toAffine.Point) (hT : IsOfFinAddOrder T) :
    p • Q + T ≠ heegnerPoint hω := by
  intro h
  have ht := sq_two_mul_sub_one hω
  obtain ⟨σ, hσ, hσt⟩ := exists_algEquiv_apply_eq_neg not_isSquare_neg_seven ht
  have hσω := apply_omega_eq hσt
  obtain ⟨R', hR'⟩ := exists_minus (by norm_num) ht hσ hσt Q
  obtain ⟨T', hT'⟩ := exists_minus (by norm_num) ht hσ hσt T
  have key := twistEquiv_heegnerPoint_sub hω σ hσω
  rw [← h] at key
  have hbc : bcK K _ (p • R' + T') = bcK K _ twistPointNeg7 := by
    rw [map_add, map_nsmul, hR', hT', ← key, ← map_nsmul, ← map_add]
    congr 1
    rw [map_add, map_nsmul, nsmul_sub]
    abel
  have hR := bcK_injective (K := K) _ hbc
  rw [eq_zero_of_bcK_eq_twistEquiv ht hT hT', add_zero] at hR
  exact hp R' hR

/-- **(h5) at `p = 3` for 11a1 over `ℚ(√−7)`, with torsion**: the Heegner point `y_K` is not in
`3E(K) + E(K)_tors`. -/
theorem heegnerPoint_ne_three_nsmul_add [Algebra.IsQuadraticExtension ℚ K] {ω : K}
    (hω : ω ^ 2 = ω - 2) (Q T : (curveK K).toAffine.Point) (hT : IsOfFinAddOrder T) :
    3 • Q + T ≠ heegnerPoint hω :=
  heegnerPoint_ne_nsmul_add_of hω three_nsmul_ne_twistPointNeg7 Q T hT

/-- **(h5) at `p = 3`**: `y_K ∉ 3E(K)`, for 11a1 and `K = ℚ(√−7)`. -/
theorem heegnerPoint_not_mem_three_nsmul [Algebra.IsQuadraticExtension ℚ K] {ω : K}
    (hω : ω ^ 2 = ω - 2) (Q : (curveK K).toAffine.Point) : 3 • Q ≠ heegnerPoint hω := by
  simpa using heegnerPoint_ne_three_nsmul_add hω Q 0
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, one_pos, by simp⟩)

end Neg7

/-! ### Discriminant `−8` and `p = 7` -/

section Neg8

variable {K : Type*} [Field K] [Algebra ℚ K] [CharZero K] [DecidableEq K]

omit [Algebra ℚ K] [CharZero K] [DecidableEq K] in
theorem sq_two_mul {s : K} (hs : s ^ 2 = -2) : (2 * s) ^ 2 = ((-8 : ℤ) : K) := by
  push_cast; linear_combination 4 * hs

omit [CharZero K] [DecidableEq K] in
/-- `y = (−3 + s, 3 + 3s)`, `s² = −2`, is a point of 11a1 over `K` (S48's point for `D = −8`). -/
theorem nonsingular_heegner_neg8 {s : K} (hs : s ^ 2 = -2) :
    (curveK K).toAffine.Nonsingular (-3 + s) (3 + 3 * s) := by
  have := LargeImage.isElliptic_curve11a2
  rw [← equation_iff_nonsingular, equation_iff]
  simp [curve11a2]
  linear_combination (19 - s) * hs

/-- S48's point `(−3 + √−2, 3 + 3√−2)` of 11a1 over `K = ℚ(√−2)`. -/
noncomputable def heegnerPointNeg8 {s : K} (hs : s ^ 2 = -2) : (curveK K).toAffine.Point :=
  .some _ _ (nonsingular_heegner_neg8 hs)

/-- `(−28, 968)` on the twist by `−8`. -/
theorem nonsingular_twistPoint_neg8' :
    ((twistModel (-8)).baseChange ℚ).toAffine.Nonsingular ((-28 : ℤ) : ℚ) ((968 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, twistModel, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- The rational point `(−28, 968)` on the twist by `−8` (S48's `twistPoint_neg8`). -/
def twistPointNeg8 : ((twistModel (-8)).baseChange ℚ).toAffine.Point :=
  .some _ _ nonsingular_twistPoint_neg8'

/-- **The minus part**: `ψ(y − σy) = (−28, 968)` on `E^{(−8)}`, with `t = 2s`. -/
theorem twistEquiv_heegnerPointNeg8_sub {s : K} (hs : s ^ 2 = -2) (σ : K ≃ₐ[ℚ] K)
    (hσs : σ s = -s) :
    twistEquiv (by norm_num) (sq_two_mul hs)
        (heegnerPointNeg8 hs - Point.map σ.toAlgHom (heegnerPointNeg8 hs)) =
      bcK K _ twistPointNeg8 := by
  have hne : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have ht := sq_two_mul hs
  have hx1 : 4 * ((-8 : ℤ) : K) * (-3 + s) = 96 - 32 * s := by push_cast; ring
  have hy1 : 4 * ((-8 : ℤ) : K) * (2 * s) * (2 * (3 + 3 * s) + 1) = 768 - 448 * s := by
    push_cast; linear_combination (-384) * hs
  obtain ⟨h1, e1⟩ : ∃ h1, twistEquiv (by norm_num) ht (heegnerPointNeg8 hs) =
      Point.some (96 - 32 * s) (768 - 448 * s) h1 :=
    ⟨_, (twistEquiv_some (D := -8) (by norm_num) ht (nonsingular_heegner_neg8 hs)).trans
      (some_eq_some hx1 hy1)⟩
  have hxs : σ.toAlgHom (-3 + s) = -3 - s := by simp [hσs, map_ofNat]; ring
  have hys : σ.toAlgHom (3 + 3 * s) = 3 - 3 * s := by simp [hσs, map_ofNat]; ring
  obtain ⟨hs', es⟩ : ∃ hs', Point.map σ.toAlgHom (heegnerPointNeg8 hs) =
      Point.some (W' := (curveK K).toAffine) (-3 - s) (3 - 3 * s) hs' :=
    ⟨_, (Point.map_some _ (nonsingular_heegner_neg8 hs)).trans (some_eq_some hxs hys)⟩
  have hx2 : 4 * ((-8 : ℤ) : K) * (-3 - s) = 96 + 32 * s := by push_cast; ring
  have hy2 : 4 * ((-8 : ℤ) : K) * (2 * s) * (2 * (3 - 3 * s) + 1) = -448 * s - 768 := by
    push_cast; linear_combination 384 * hs
  obtain ⟨h2, e2⟩ : ∃ h2, twistEquiv (by norm_num) ht (Point.some (-3 - s) (3 - 3 * s) hs') =
      Point.some (96 + 32 * s) (-448 * s - 768) h2 :=
    ⟨_, (twistEquiv_some (D := -8) (by norm_num) ht hs').trans (some_eq_some hx2 hy2)⟩
  obtain ⟨h3, e3⟩ := bcK_some (K := K) nonsingular_twistPoint_neg8'
  rw [map_sub, e1, es, e2, twistPointNeg8, e3]
  refine some_sub_some _ _ _ ?_ (ℓ := 14) ?_ ?_ ?_
  · intro h
    exact hne (by linear_combination (-1 / 64 : K) * h)
  · simp [twistModel, Affine.negY]; ring
  · simp [twistModel, Affine.addX]; ring
  · simp [twistModel, Affine.addY, Affine.negAddY, Affine.addX, Affine.negY]; ring

theorem nonsingular_twistPoint_neg8_zmod_five :
    ((twistModel (-8)).map (Int.castRingHom (ZMod 5))).toAffine.Nonsingular ((-28 : ℤ) : ZMod 5)
      ((968 : ℤ) : ZMod 5) := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

/-- **`E^{(−8)}(ℚ)` is torsion-free**: `5·7 = 35` and `13·18 = 234` are coprime. -/
theorem torsion_twistModel_neg8_eq_bot :
    AddCommGroup.torsion ((twistModel (-8)).baseChange ℚ).toAffine.Point = ⊥ :=
  S51.torsion_eq_bot_of_coprime (twistModel (-8)) (p := 5) (q := 13)
    (by rw [Δ_twistModel]; norm_num) (by rw [Δ_twistModel]; norm_num)
    card_twistModel_neg8_zmod_five card_twistModel_neg8_zmod_thirteen (by norm_num)

/-- **`(−28, 968)` is not divisible by 7 in `E^{(−8)}(ℚ)`**: `#E^{(−8)}(𝔽₅) = 7` and its reduction
`(2, 3)` is not zero. -/
theorem seven_nsmul_ne_twistPointNeg8 (R : ((twistModel (-8)).baseChange ℚ).toAffine.Point) :
    7 • R ≠ twistPointNeg8 :=
  nsmul_ne_some_of_card (twistModel (-8)) 5 (by rw [Δ_twistModel]; norm_num)
    nonsingular_twistPoint_neg8' nonsingular_twistPoint_neg8_zmod_five (p := 7) (m := 1)
    (by rw [card_twistModel_neg8_zmod_five]) (by rw [one_nsmul]; exact Point.some_ne_zero _) R

/-- **The `D = −8` point is not in `7E(K) + E(K)_tors`**, for `K = ℚ(√−2)`. -/
theorem heegnerPointNeg8_ne_seven_nsmul_add [Algebra.IsQuadraticExtension ℚ K] {s : K}
    (hs : s ^ 2 = -2) (Q T : (curveK K).toAffine.Point) (hT : IsOfFinAddOrder T) :
    7 • Q + T ≠ heegnerPointNeg8 hs := by
  intro h
  have ht := sq_two_mul hs
  have hD : ¬IsSquare ((-8 : ℤ) : ℚ) := fun h ↦ by
    have := h.nonneg
    norm_num at this
  obtain ⟨σ, hσ, hσt⟩ := exists_algEquiv_apply_eq_neg hD ht
  have hσs : σ s = -s := by
    have h2 := hσt
    simp only [map_mul, map_ofNat] at h2
    linear_combination h2 / 2
  obtain ⟨R', hR'⟩ := exists_minus (by norm_num) ht hσ hσt Q
  obtain ⟨T', hT'⟩ := exists_minus (by norm_num) ht hσ hσt T
  have key := twistEquiv_heegnerPointNeg8_sub hs σ hσs
  rw [← h] at key
  have hbc : bcK K _ (7 • R' + T') = bcK K _ twistPointNeg8 := by
    rw [map_add, map_nsmul, hR', hT', ← key, ← map_nsmul, ← map_add]
    congr 1
    rw [map_add, map_nsmul]
    abel
  have hR := bcK_injective (K := K) _ hbc
  have hT'0 : T' = 0 := by
    have hmem : T' ∈ AddCommGroup.torsion ((twistModel (-8)).baseChange ℚ).toAffine.Point := by
      rw [AddCommGroup.mem_torsion]
      obtain ⟨n, hn, hnT⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hT
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, bcK_injective (K := K) _ ?_⟩
      rw [map_nsmul, hT', ← map_nsmul, nsmul_sub, ← map_nsmul, hnT]
      simp
    rw [torsion_twistModel_neg8_eq_bot] at hmem
    exact AddSubgroup.mem_bot.mp hmem
  rw [hT'0, add_zero] at hR
  exact seven_nsmul_ne_twistPointNeg8 R' hR

/-- **(h5) at `p = 7`** for the `D = −8` point: it is not in `7E(K)`. -/
theorem heegnerPointNeg8_not_mem_seven_nsmul [Algebra.IsQuadraticExtension ℚ K] {s : K}
    (hs : s ^ 2 = -2) (Q : (curveK K).toAffine.Point) : 7 • Q ≠ heegnerPointNeg8 hs := by
  simpa using heegnerPointNeg8_ne_seven_nsmul_add hs Q 0
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, one_pos, by simp⟩)

end Neg8

/-! ### The fields `ℚ(√−7)` and `ℚ(√−2)` as quadratic algebras -/

section Concrete

open QuadraticAlgebra

/-- `X² − X + 2` has no rational root, so `ℚ[ω]`, `ω² = ω − 2`, is a field. -/
theorem fact_neg7 : Fact (∀ r : ℚ, r ^ 2 ≠ -2 + 1 * r) :=
  ⟨fun r h ↦ by nlinarith [sq_nonneg (2 * r - 1)]⟩

/-- `X² + 2` has no rational root, so `ℚ[√−2]` is a field. -/
theorem fact_neg2 : Fact (∀ r : ℚ, r ^ 2 ≠ -2 + 0 * r) :=
  ⟨fun r h ↦ by nlinarith [sq_nonneg r]⟩

attribute [local instance] fact_neg7 fact_neg2

theorem omega_sq_neg7 : (ω : QuadraticAlgebra ℚ (-2) 1) ^ 2 = ω - 2 := by
  rw [sq, omega_mul_omega_eq_mk]; ext <;> simp

theorem omega_sq_neg2 : (ω : QuadraticAlgebra ℚ (-2) 0) ^ 2 = -2 := by
  rw [sq, omega_mul_omega_eq_mk]; ext <;> simp

/-- **(h5) at `p = 3` over the field `ℚ[ω]`, `ω² = ω − 2`**: the hypotheses of
`heegnerPoint_ne_three_nsmul_add` are met by Mathlib's quadratic algebra. -/
theorem heegnerPoint_ne_three_nsmul_add_quadraticAlgebra
    (Q T : (curveK (QuadraticAlgebra ℚ (-2) 1)).toAffine.Point) (hT : IsOfFinAddOrder T) :
    3 • Q + T ≠ heegnerPoint omega_sq_neg7 :=
  heegnerPoint_ne_three_nsmul_add omega_sq_neg7 Q T hT

/-- **`p = 7` over the field `ℚ[√−2]`.** -/
theorem heegnerPointNeg8_ne_seven_nsmul_add_quadraticAlgebra
    (Q T : (curveK (QuadraticAlgebra ℚ (-2) 0)).toAffine.Point) (hT : IsOfFinAddOrder T) :
    7 • Q + T ≠ heegnerPointNeg8 omega_sq_neg2 :=
  heegnerPointNeg8_ne_seven_nsmul_add omega_sq_neg2 Q T hT

/-- **The rank of `E(ℚ[ω])` is the rank of `E^{(−7)}(ℚ)`, and positive.** -/
theorem finrank_curveK_quadraticAlgebra :
    Module.finrank ℤ (curveK (QuadraticAlgebra ℚ (-2) 1)).toAffine.Point =
        Module.finrank ℤ ((twistModel (-7)).baseChange ℚ).toAffine.Point ∧
      0 < Module.finrank ℤ (curveK (QuadraticAlgebra ℚ (-2) 1)).toAffine.Point :=
  finrank_curveK_neg7 omega_sq_neg7

end Concrete

end TauTrack.Index11
