module

public import TauTrack.Corners.BSD99.MinusPart99
public import TauTrack.Corners.BSD99.LocalConditions99
public import TauTrack.Index11.Rank
public import TauTrack.Index11.Saturation

/-!
# The Heegner point of `E₉₉` over `ℚ(√−2)` and Kolyvagin's hypothesis (h5)

Let `K ⊇ ℚ` be a quadratic field containing `s` with `s² = −2`, and
`E₉₉ : y² − 3y = x³ + 3x² − 9`.

* `heegnerPoint99`: **`y_K = (−1/2, 3/2 + 7s/4) ∈ E₉₉(K)`**. Numerically (see below) this is,
  up to sign, the image of the Heegner point of discriminant `−8` on `X₀(99)` under the modular
  parametrisation; that identification is not proved here.
* `psi99`: **the twist map** `ψ : E₉₉(K) ≃+ E^{(−8)}(K)`, `(x, y) ↦ (−2x − 2, −2sy + 3s)`, onto
  `E^{(−8)} : Y² = X³ − 12X + 38` (`MinusPart99.lean`); `map_psi99`: `σψ(P) = −ψ(σP)` when
  `σs = −s`.
* `psi99_heegnerPoint99`: `ψ(y_K) = (−1, 7)`, and `map_heegnerPoint99`: `σy_K = −y_K`. So
  `y_K` spans the minus part, with index `1` relative to the point `(−1, 7)`.
* **`heegnerPoint99_ne_nsmul_add`: `y_K ∉ nE₉₉(K) + E₉₉(K)_tors` for every odd `n ≥ 3`**, and
  `heegnerPoint99_not_mem_nsmul`: **(h5) of `LocalTamagawa.kolyvagin_over_rat_of_sign_neg_one_of_vanishing`
  for `y_K` at every odd prime `p`**. If `n • Q + T₀ = y_K`, then
  `2(−1, 7) = ψ(y_K − σy_K) = n ψ(Q − σQ) + ψ(T₀ − σT₀)`, the two terms descend to `E^{(−8)}(ℚ)`,
  the torsion term vanishes, and `(−1, 7) ∈ nE^{(−8)}(ℚ)` since `n` is odd
  (`MinusPart99.nsmul_ne_pointT` excludes this).

## Numerical identification

`scripts/numerics/corners/bsd99/bsd99_heegner.py` sums `Σ aₙ(E₉₉) qⁿ/n` at the Heegner point
`τ = (−116 + √−8)/198` of `X₀(99)` (the form `[99, 116, 34]`) and maps it to `E₉₉(ℂ)`, and also
evaluates the twisted sum `(φ₁₁(τ + 1/3) − φ₁₁(τ + 2/3))/√−3` of the level-11 parametrisation.
Both give `(1/2, −1/2 ∓ 7√−2/4)` on the minimal model `y² + y = x³ − 3x − 5`, which is `∓y_K`
after `x ↦ x − 1`, `y ↦ y + 2`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauTrack.Corners.BSD99

open TauTrack.Corners.Twists.Twist99 (curve99 E99)
open TauTrack.Index11

section Point

variable {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]

/-- `E₉₉` over `K`. -/
abbrev E99K (K : Type*) [Field K] [Algebra ℚ K] : WeierstrassCurve K := E99.baseChange K

/-- `E^{(−8)}` over `K`. -/
abbrev curveTK (K : Type*) [Field K] [Algebra ℚ K] : WeierstrassCurve K :=
  (curveT.baseChange ℚ).baseChange K

omit [Algebra ℚ K] in
theorem ne_zero_of_sq_eq_neg_two {s : K} (hs : s ^ 2 = -2) : s ≠ 0 := by
  rintro rfl
  have h : (2 : K) = 0 := by linear_combination hs
  exact two_ne_zero h

/-- The change of variables `u = s`, `r = −2`, `s' = 0`, `t = 3s` (with `s² = −2`). -/
def twistChange99 {s : K} (hs : s ^ 2 = -2) : VariableChange K where
  u := Units.mk0 s (ne_zero_of_sq_eq_neg_two hs)
  r := -2
  s := 0
  t := 3 * s

theorem twistChange99_smul {s : K} (hs : s ^ 2 = -2) :
    twistChange99 hs • curveTK K = E99K K := by
  have hs0 := ne_zero_of_sq_eq_neg_two hs
  have h6 : s ^ 6 = -8 := by rw [show s ^ 6 = (s ^ 2) ^ 3 by ring, hs]; norm_num
  ext <;> simp [twistChange99, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, curveT, curve99]
  · field_simp; linear_combination (-1 : K) * hs
  · field_simp; linear_combination hs
  · right; norm_num
  · rw [h6, mul_pow, hs]; norm_num

variable [DecidableEq K]

/-- **The twist map** `ψ : E₉₉(K) ≃+ E^{(−8)}(K)`. -/
noncomputable def psi99 {s : K} (hs : s ^ 2 = -2) :
    (E99K K).toAffine.Point ≃+ (curveTK K).toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point)
    (twistChange99_smul hs).symm).trans
    (Affine.Point.addEquivVariableChange (curveTK K) (twistChange99 hs))

omit [DecidableEq K] in
theorem nonsingular_psi99 {s : K} (hs : s ^ 2 = -2) {x y : K}
    (h : (E99K K).toAffine.Nonsingular x y) :
    (curveTK K).toAffine.Nonsingular (-2 * x - 2) (-2 * s * y + 3 * s) := by
  have hx : ((twistChange99 hs).u : K) ^ 2 * x + (twistChange99 hs).r = -2 * x - 2 := by
    simp only [twistChange99, Units.val_mk0]; linear_combination x * hs
  have hy : ((twistChange99 hs).u : K) ^ 3 * y + ((twistChange99 hs).u : K) ^ 2 *
      (twistChange99 hs).s * x + (twistChange99 hs).t = -2 * s * y + 3 * s := by
    simp only [twistChange99, Units.val_mk0]; linear_combination s * y * hs
  exact hx ▸ hy ▸ (Affine.variableChange_nonsingular _ _ x y).mpr
    ((twistChange99_smul hs).symm ▸ h)

/-- The twist map on coordinates: `(x, y) ↦ (−2x − 2, −2sy + 3s)`. -/
theorem psi99_some {s : K} (hs : s ^ 2 = -2) {x y : K} (h : (E99K K).toAffine.Nonsingular x y) :
    psi99 hs (.some x y h) = .some _ _ (nonsingular_psi99 hs h) := by
  rw [psi99, AddEquiv.trans_apply, AddEquiv.cast_apply,
    Affine.Point.cast_some (twistChange99_smul hs).symm,
    Affine.Point.coe_addEquivVariableChange, Affine.Point.equivVariableChange_some,
    Affine.Point.some.injEq]
  constructor <;> simp only [twistChange99, Units.val_mk0]
  · linear_combination x * hs
  · linear_combination s * y * hs

/-- **The twist map is anti-equivariant**: `σψ(P) = −ψ(σP)` when `σs = −s`. -/
theorem map_psi99 {s : K} (hs : s ^ 2 = -2) (σ : K ≃ₐ[ℚ] K) (hσs : σ s = -s)
    (P : (E99K K).toAffine.Point) :
    Affine.Point.map σ.toAlgHom (psi99 hs P) = -psi99 hs (Affine.Point.map σ.toAlgHom P) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [← Affine.Point.zero_def]
  · simp only [psi99_some, Affine.Point.map_some, Affine.Point.neg_some,
      Affine.Point.some.injEq]
    constructor
    · simp [map_ofNat]
    · simp [hσs, curveT, Affine.negY, map_ofNat]
      ring

/-- **The minus part descends**: `ψ(P − σP)` is the base change of a point of `E^{(−8)}(ℚ)`. -/
theorem exists_minus99 [Algebra.IsQuadraticExtension ℚ K] {s : K} (hs : s ^ 2 = -2)
    {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1) (hσs : σ s = -s) (P : (E99K K).toAffine.Point) :
    ∃ R : (curveT.baseChange ℚ).toAffine.Point,
      bcK K _ R = psi99 hs (P - Affine.Point.map σ.toAlgHom P) := by
  obtain ⟨R, hR⟩ := Affine.Point.exists_baseChange_eq_of_map_eq K hσ
    (R := psi99 hs (P - Affine.Point.map σ.toAlgHom P)) (by
      rw [map_psi99 hs σ hσs, map_sub, map_map_of_quadratic, ← map_neg, neg_sub])
  exact ⟨R, hR⟩

omit [DecidableEq K] in
/-- `y_K = (−1/2, 3/2 + 7s/4)` is a point of `E₉₉` over `K`. -/
theorem nonsingular_heegnerPoint99 {s : K} (hs : s ^ 2 = -2) :
    (E99K K).toAffine.Nonsingular (-1 / 2) (3 / 2 + 7 * s / 4) := by
  rw [← equation_iff_nonsingular, equation_iff]
  simp [curve99]
  linear_combination (49 / 16 : K) * hs

/-- **The Heegner point `y_K = (−1/2, 3/2 + 7s/4)` of `E₉₉` over `K = ℚ(s)`, `s² = −2`.** -/
noncomputable def heegnerPoint99 {s : K} (hs : s ^ 2 = -2) : (E99K K).toAffine.Point :=
  .some _ _ (nonsingular_heegnerPoint99 hs)

/-- **`ψ(y_K) = (−1, 7)`.** -/
theorem psi99_heegnerPoint99 {s : K} (hs : s ^ 2 = -2) :
    psi99 hs (heegnerPoint99 hs) = bcK K _ pointT := by
  obtain ⟨h3, e3⟩ := bcK_some (K := K) nonsingular_pointT
  rw [heegnerPoint99, psi99_some, pointT, e3, Affine.Point.some.injEq]
  constructor
  · simp; norm_num
  · simp; linear_combination (-7 / 2 : K) * hs

/-- **`σy_K = −y_K`** when `σs = −s`. -/
theorem map_heegnerPoint99 {s : K} (hs : s ^ 2 = -2) (σ : K ≃ₐ[ℚ] K) (hσs : σ s = -s) :
    Affine.Point.map σ.toAlgHom (heegnerPoint99 hs) = -heegnerPoint99 hs := by
  rw [heegnerPoint99, Affine.Point.map_some, Affine.Point.neg_some, Affine.Point.some.injEq]
  constructor
  · simp [map_ofNat]
  · simp [hσs, curve99, Affine.negY, map_ofNat]
    ring

/-- **`y_K ∉ nE₉₉(K) + E₉₉(K)_tors` for every odd `n ≥ 3`.** -/
theorem heegnerPoint99_ne_nsmul_add [Algebra.IsQuadraticExtension ℚ K] {s : K}
    (hs : s ^ 2 = -2) {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (Q T₀ : (E99K K).toAffine.Point)
    (hT₀ : IsOfFinAddOrder T₀) : n • Q + T₀ ≠ heegnerPoint99 hs := by
  intro h
  have ht : (2 * s) ^ 2 = ((-8 : ℤ) : K) := by push_cast; linear_combination 4 * hs
  have hD : ¬IsSquare ((-8 : ℤ) : ℚ) := fun h ↦ by
    have := h.nonneg
    norm_num at this
  obtain ⟨σ, hσ, hσt⟩ := exists_algEquiv_apply_eq_neg hD ht
  have hσs : σ s = -s := by
    have h2 := hσt
    simp only [map_mul, map_ofNat] at h2
    linear_combination h2 / 2
  obtain ⟨R', hR'⟩ := exists_minus99 hs hσ hσs Q
  obtain ⟨T', hT'⟩ := exists_minus99 hs hσ hσs T₀
  have key : psi99 hs (heegnerPoint99 hs - Affine.Point.map σ.toAlgHom (heegnerPoint99 hs)) =
      bcK K _ (2 • pointT) := by
    rw [map_heegnerPoint99 hs σ hσs, sub_neg_eq_add, ← two_nsmul, map_nsmul,
      psi99_heegnerPoint99, map_nsmul]
  rw [← h] at key
  have hbc : bcK K _ (n • R' + T') = bcK K _ (2 • pointT) := by
    rw [map_add, map_nsmul, hR', hT', ← key, ← map_nsmul, ← map_add]
    congr 1
    rw [map_add, map_nsmul, nsmul_sub]
    abel
  have hR := bcK_injective (K := K) _ hbc
  have hT'0 : T' = 0 := by
    have hmem : T' ∈ AddCommGroup.torsion (curveT.baseChange ℚ).toAffine.Point := by
      rw [AddCommGroup.mem_torsion]
      obtain ⟨m, hm, hmT⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hT₀
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, bcK_injective (K := K) _ ?_⟩
      rw [map_nsmul, hT', ← map_nsmul, nsmul_sub, ← map_nsmul, hmT]
      simp
    rw [torsion_curveT_eq_bot] at hmem
    exact AddSubgroup.mem_bot.mp hmem
  rw [hT'0, add_zero] at hR
  obtain ⟨k, rfl⟩ := hodd
  refine nsmul_ne_pointT hn (pointT - k • R') ?_
  rw [nsmul_sub, smul_comm, hR, smul_smul, show k * 2 = 2 * k by ring, add_nsmul, one_nsmul,
    add_sub_cancel_left]

/-- **Kolyvagin's hypothesis (h5) for `E₉₉` over `ℚ(√−2)`**: for every odd prime `p`, the point
`y_K` is not in `pE₉₉(K)`. -/
theorem heegnerPoint99_not_mem_nsmul [Algebra.IsQuadraticExtension ℚ K] {s : K}
    (hs : s ^ 2 = -2) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (Q : (E99K K).toAffine.Point) :
    p • Q ≠ heegnerPoint99 hs := by
  have hn : 3 ≤ p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  simpa using heegnerPoint99_ne_nsmul_add hs hn (hp.odd_of_ne_two hp2) Q 0
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, one_pos, by simp⟩)

end Point

end TauTrack.Corners.BSD99
