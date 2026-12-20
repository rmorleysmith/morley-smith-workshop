module

public import TauTrack.Index11.FieldsNeg19Neg43

/-!
# The minus parts of the Heegner points of 11a1 over `ℚ(√−19)` and `ℚ(√−43)`

On `E^{(D)} = twistModel D` (`V² = U³ − 4DU² − 160D²U − 1264D³`), with the twist map `ψ` of
`Twist.lean`:

| `D` | `T = ψ(y_K − σy_K)` | `G` with `T = 2G` | `#E^{(D)}(𝔽₃)`, `#E^{(D)}(𝔽₅)` |
|---|---|---|---|
| `−19` | `(1065/4, 33517/8)` | `(−171, −3971)` | `3`, `5` |
| `−43` | `(769209/16, 675794317/64)` | `(−2967/4, −20339/8)` | `3`, `7` |

* `twistEquiv_heegnerPointNeg19_sub`, `twistEquiv_heegnerPointNeg43_sub`: the minus part of the
  Heegner point is `T`.
* `two_nsmul_twistGenNeg19`, `two_nsmul_twistGenNeg43`: `T = 2G`.
* `torsion_twistModel_neg19_eq_bot`, `torsion_twistModel_neg43_eq_bot`: `E^{(D)}(ℚ)` is
  torsion-free.
* `ne_nsmul_add_of_twistEquiv_sub` (any `D`): a point `P` of 11a1 over `K = ℚ(√D)` whose minus
  part `T₀ ∈ E^{(D)}(ℚ)` is not in `nE^{(D)}(ℚ)` is not in `nE(K) + E(K)_tors`, when `E^{(D)}(ℚ)`
  is torsion-free. `heegnerPointNeg19_ne_nsmul_add_of`, `heegnerPointNeg43_ne_nsmul_add_of` are
  the two cases.

Witness: `scripts/numerics/heegner_level11_fields.py` (the minus parts) and
`scripts/numerics/height_bound_11a1_fields.py` (`T = 2G`, the point counts).
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti.WorkedExamples TauTrack.S48

namespace TauTrack.Index11

attribute [local instance] fact_prime_five

/-! ### Two general lemmas -/

/-- The double of an affine point, given the slope `ℓ` of the tangent. -/
theorem two_nsmul_some {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F}
    {x y x' y' ℓ : F} (h : W.toAffine.Nonsingular x y) (h' : W.toAffine.Nonsingular x' y')
    (hy : y ≠ W.toAffine.negY x y)
    (hℓ : 3 * x ^ 2 + 2 * W.toAffine.a₂ * x + W.toAffine.a₄ - W.toAffine.a₁ * y =
      ℓ * (y - W.toAffine.negY x y))
    (hx' : x' = W.toAffine.addX x x ℓ) (hy' : y' = W.toAffine.addY x x y ℓ) :
    2 • Point.some _ _ h = Point.some _ _ h' := by
  rw [two_nsmul, Point.add_self_of_Y_ne hy, Point.some.injEq]
  have hsl : W.toAffine.slope x x y y = ℓ := by
    rw [Affine.slope_of_Y_ne rfl hy, div_eq_iff (sub_ne_zero.mpr hy)]
    exact hℓ
  rw [hsl]
  exact ⟨hx'.symm, hy'.symm⟩

section MinusPart

variable {K : Type*} [Field K] [Algebra ℚ K] [CharZero K] [DecidableEq K]

/-- **Non-divisibility from the minus part.** Let `K = ℚ(t)`, `t² = D`, and let `P` be a point of
11a1 over `K` whose minus part `ψ(P − σP)` is the rational point `T₀` of the twist `E^{(D)}`. If
`E^{(D)}(ℚ)` is torsion-free and `T₀ ∉ nE^{(D)}(ℚ)`, then `P ∉ nE(K) + E(K)_tors`: the minus part
of a relation `P = nQ + T` would be `T₀ = nR′`. -/
theorem ne_nsmul_add_of_twistEquiv_sub [Algebra.IsQuadraticExtension ℚ K] {D : ℤ} (hD : D ≠ 0)
    (hsq : ¬IsSquare (D : ℚ))
    (htors : AddCommGroup.torsion ((twistModel D).baseChange ℚ).toAffine.Point = ⊥) {t : K}
    (ht : t ^ 2 = D) {P : (curveK K).toAffine.Point}
    {T₀ : ((twistModel D).baseChange ℚ).toAffine.Point}
    (hP : ∀ σ : K ≃ₐ[ℚ] K, σ t = -t →
      twistEquiv hD ht (P - Point.map σ.toAlgHom P) = bcK K _ T₀)
    {n : ℕ} (hn : ∀ R : ((twistModel D).baseChange ℚ).toAffine.Point, n • R ≠ T₀)
    (Q T : (curveK K).toAffine.Point) (hT : IsOfFinAddOrder T) : n • Q + T ≠ P := by
  intro h
  obtain ⟨σ, hσ, hσt⟩ := exists_algEquiv_apply_eq_neg hsq ht
  obtain ⟨R', hR'⟩ := exists_minus hD ht hσ hσt Q
  obtain ⟨T', hT'⟩ := exists_minus hD ht hσ hσt T
  have hT0 : T' = 0 := by
    have hmem : T' ∈ AddCommGroup.torsion ((twistModel D).baseChange ℚ).toAffine.Point := by
      rw [AddCommGroup.mem_torsion]
      obtain ⟨k, hk, hkT⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hT
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, bcK_injective (K := K) _ ?_⟩
      rw [map_nsmul, hT', ← map_nsmul, nsmul_sub, ← map_nsmul, hkT]
      simp
    rw [htors] at hmem
    exact AddSubgroup.mem_bot.mp hmem
  have key := hP σ hσt
  rw [← h] at key
  have hbc : bcK K _ (n • R' + T') = bcK K _ T₀ := by
    rw [map_add, map_nsmul, hR', hT', ← key, ← map_nsmul, ← map_add]
    congr 1
    rw [map_add, map_nsmul, nsmul_sub]
    abel
  have hR := bcK_injective (K := K) _ hbc
  rw [hT0, add_zero] at hR
  exact hn R' hR

end MinusPart

/-! ### `D = −19` -/

/-- `(1065 / 4, 33517 / 8)` on the twist by `−19`. -/
theorem nonsingular_twistPoint_neg19' :
    ((twistModel (-19)).baseChange ℚ).toAffine.Nonsingular (1065 / 4 : ℚ) (33517 / 8) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, twistModel, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- The rational point `T = (1065 / 4, 33517 / 8)` on the twist by `−19`. -/
def twistPointNeg19 : ((twistModel (-19)).baseChange ℚ).toAffine.Point :=
  .some _ _ nonsingular_twistPoint_neg19'

/-- `(-171, -3971)` on the twist by `−19`. -/
theorem nonsingular_twistGen_neg19' :
    ((twistModel (-19)).baseChange ℚ).toAffine.Nonsingular ((-171 : ℤ) : ℚ) ((-3971 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, twistModel, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- The rational point `G = (-171, -3971)` on the twist by `−19`. -/
def twistGenNeg19 : ((twistModel (-19)).baseChange ℚ).toAffine.Point :=
  .some _ _ nonsingular_twistGen_neg19'

/-- **`T = 2G`** on `E^{(−19)}`. -/
theorem two_nsmul_twistGenNeg19 : 2 • twistGenNeg19 = twistPointNeg19 := by
  refine two_nsmul_some _ _ (ℓ := -1 / 2) ?_ ?_ ?_ ?_
  all_goals
    simp only [WeierstrassCurve.baseChange, twistModel, Affine.negY, Affine.addX, Affine.addY,
      Affine.negAddY, map_a₁, map_a₂, map_a₃, map_a₄]
    norm_num

section Neg19

variable {K : Type*} [Field K] [Algebra ℚ K] [CharZero K] [DecidableEq K]

/-- **The minus part of the Heegner point**: `ψ(y_K − σy_K) = (1065 / 4, 33517 / 8)` on
`E^{(−19)}`. -/
theorem twistEquiv_heegnerPointNeg19_sub {ω : K} (hω : ω ^ 2 = ω - 5) (σ : K ≃ₐ[ℚ] K)
    (hσω : σ ω = 1 - ω) :
    twistEquiv (by norm_num) (sq_two_mul_sub_one_neg19 hω)
        (heegnerPointNeg19 hω - Point.map σ.toAlgHom (heegnerPointNeg19 hω)) =
      bcK K _ twistPointNeg19 := by
  have ht := sq_two_mul_sub_one_neg19 hω
  have hne : 2 * ω - 1 ≠ 0 := by
    intro h
    rw [h] at ht
    norm_num at ht
  have hx1 : 4 * ((-19 : ℤ) : K) * (4 * ω - 9) = -304 * ω + 684 := by push_cast; ring
  have hy1 : 4 * ((-19 : ℤ) : K) * (2 * ω - 1) * (2 * (4 * ω + 35) + 1) =
      -11400 * ω + 11476 := by
    push_cast; linear_combination (-1216) * hω
  obtain ⟨h1, e1⟩ : ∃ h1, twistEquiv (by norm_num) ht (heegnerPointNeg19 hω) =
      Point.some (-304 * ω + 684) (-11400 * ω + 11476) h1 :=
    ⟨_, (twistEquiv_some (D := -19) (by norm_num) ht (nonsingular_heegner_neg19 hω)).trans
      (some_eq_some hx1 hy1)⟩
  have hxs : σ.toAlgHom (4 * ω - 9) = -4 * ω - 5 := by simp [hσω, map_ofNat]; ring
  have hys : σ.toAlgHom (4 * ω + 35) = -4 * ω + 39 := by simp [hσω, map_ofNat]; ring
  obtain ⟨hs, es⟩ : ∃ hs, Point.map σ.toAlgHom (heegnerPointNeg19 hω) =
      Point.some (W' := (curveK K).toAffine) (-4 * ω - 5) (-4 * ω + 39) hs :=
    ⟨_, (Point.map_some _ (nonsingular_heegner_neg19 hω)).trans (some_eq_some hxs hys)⟩
  have hx2 : 4 * ((-19 : ℤ) : K) * (-4 * ω - 5) = 304 * ω + 380 := by push_cast; ring
  have hy2 : 4 * ((-19 : ℤ) : K) * (2 * ω - 1) * (2 * (-4 * ω + 39) + 1) =
      -11400 * ω - 76 := by
    push_cast; linear_combination (1216) * hω
  obtain ⟨h2, e2⟩ : ∃ h2, twistEquiv (by norm_num) ht
      (Point.some (-4 * ω - 5) (-4 * ω + 39) hs) =
      Point.some (304 * ω + 380) (-11400 * ω - 76) h2 :=
    ⟨_, (twistEquiv_some (D := -19) (by norm_num) ht hs).trans (some_eq_some hx2 hy2)⟩
  obtain ⟨h3, e3⟩ := bcK_some (K := K) nonsingular_twistPoint_neg19'
  rw [map_sub, e1, es, e2, twistPointNeg19, e3]
  refine some_sub_some _ _ _ ?_ (ℓ := 75 / 2) ?_ ?_ ?_
  · intro h
    exact hne (by linear_combination (-1 / 304 : K) * h)
  · simp [twistModel, Affine.negY]; ring
  · simp [twistModel, Affine.addX]; ring
  · simp [twistModel, Affine.addY, Affine.negAddY, Affine.addX, Affine.negY]; ring

end Neg19

theorem isElliptic_twistModel_neg19_zmod_three :
    ((twistModel (-19)).map (Int.castRingHom (ZMod 3))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

theorem isElliptic_twistModel_neg19_zmod_five :
    ((twistModel (-19)).map (Int.castRingHom (ZMod 5))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

/-- `#E^{(−19)}(𝔽₃) = 3`. -/
theorem card_twistModel_neg19_zmod_three :
    Nat.card ((twistModel (-19)).map (Int.castRingHom (ZMod 3))).toAffine.Point = 3 := by
  have := isElliptic_twistModel_neg19_zmod_three
  rw [card_point_zmod]; decide +kernel

/-- `#E^{(−19)}(𝔽₅) = 5`. -/
theorem card_twistModel_neg19_zmod_five :
    Nat.card ((twistModel (-19)).map (Int.castRingHom (ZMod 5))).toAffine.Point = 5 := by
  have := isElliptic_twistModel_neg19_zmod_five
  rw [card_point_zmod]; decide +kernel

/-- **`E^{(−19)}(ℚ)` is torsion-free**: `3·#E^{(−19)}(𝔽₃) = 9` and
`5·#E^{(−19)}(𝔽₅) = 25` are coprime (S51's two-prime certificate). -/
theorem torsion_twistModel_neg19_eq_bot :
    AddCommGroup.torsion ((twistModel (-19)).baseChange ℚ).toAffine.Point = ⊥ :=
  S51.torsion_eq_bot_of_coprime (twistModel (-19)) (p := 3) (q := 5)
    (by rw [Δ_twistModel]; norm_num) (by rw [Δ_twistModel]; norm_num)
    card_twistModel_neg19_zmod_three card_twistModel_neg19_zmod_five (by norm_num)

/-- **The Heegner point over `ℚ(√−19)` is not in `pE(K) + E(K)_tors`** as soon as its minus
part `twistPointNeg19` is not in `pE^{(−19)}(ℚ)`. -/
theorem heegnerPointNeg19_ne_nsmul_add_of {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]
    [DecidableEq K] [Algebra.IsQuadraticExtension ℚ K] {ω : K} (hω : ω ^ 2 = ω - 5) {p : ℕ}
    (hp : ∀ R : ((twistModel (-19)).baseChange ℚ).toAffine.Point, p • R ≠ twistPointNeg19)
    (Q T : (curveK K).toAffine.Point) (hT : IsOfFinAddOrder T) :
    p • Q + T ≠ heegnerPointNeg19 hω :=
  ne_nsmul_add_of_twistEquiv_sub (by norm_num)
    (fun h ↦ by have := h.nonneg; norm_num at this) torsion_twistModel_neg19_eq_bot
    (sq_two_mul_sub_one_neg19 hω)
    (fun σ hσt ↦ twistEquiv_heegnerPointNeg19_sub hω σ (apply_omega_eq hσt)) hp Q T hT

/-- **The Heegner point over `ℚ(√−19)` is not in `pE(K)`** as soon as its minus part
`twistPointNeg19` is not in `pE^{(−19)}(ℚ)`. -/
theorem heegnerPointNeg19_not_mem_nsmul_of {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]
    [DecidableEq K] [Algebra.IsQuadraticExtension ℚ K] {ω : K} (hω : ω ^ 2 = ω - 5) {p : ℕ}
    (hp : ∀ R : ((twistModel (-19)).baseChange ℚ).toAffine.Point, p • R ≠ twistPointNeg19)
    (Q : (curveK K).toAffine.Point) : p • Q ≠ heegnerPointNeg19 hω := by
  simpa using heegnerPointNeg19_ne_nsmul_add_of hω hp Q 0
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, one_pos, by simp⟩)

/-! ### `D = −43` -/

/-- `(769209 / 16, 675794317 / 64)` on the twist by `−43`. -/
theorem nonsingular_twistPoint_neg43' :
    ((twistModel (-43)).baseChange ℚ).toAffine.Nonsingular (769209 / 16 : ℚ) (675794317 / 64) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, twistModel, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- The rational point `T = (769209 / 16, 675794317 / 64)` on the twist by `−43`. -/
def twistPointNeg43 : ((twistModel (-43)).baseChange ℚ).toAffine.Point :=
  .some _ _ nonsingular_twistPoint_neg43'

/-- `(-2967 / 4, -20339 / 8)` on the twist by `−43`. -/
theorem nonsingular_twistGen_neg43' :
    ((twistModel (-43)).baseChange ℚ).toAffine.Nonsingular (-2967 / 4 : ℚ) (-20339 / 8) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, twistModel, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- The rational point `G = (-2967 / 4, -20339 / 8)` on the twist by `−43`. -/
def twistGenNeg43 : ((twistModel (-43)).baseChange ℚ).toAffine.Point :=
  .some _ _ nonsingular_twistGen_neg43'

/-- **`T = 2G`** on `E^{(−43)}`. -/
theorem two_nsmul_twistGenNeg43 : 2 • twistGenNeg43 = twistPointNeg43 := by
  refine two_nsmul_some _ _ (ℓ := -865 / 4) ?_ ?_ ?_ ?_
  all_goals
    simp only [WeierstrassCurve.baseChange, twistModel, Affine.negY, Affine.addX, Affine.addY,
      Affine.negAddY, map_a₁, map_a₂, map_a₃, map_a₄]
    norm_num

section Neg43

variable {K : Type*} [Field K] [Algebra ℚ K] [CharZero K] [DecidableEq K]

/-- **The minus part of the Heegner point**: `ψ(y_K − σy_K) = (769209 / 16, 675794317 / 64)` on
`E^{(−43)}`. -/
theorem twistEquiv_heegnerPointNeg43_sub {ω : K} (hω : ω ^ 2 = ω - 11) (σ : K ≃ₐ[ℚ] K)
    (hσω : σ ω = 1 - ω) :
    twistEquiv (by norm_num) (sq_two_mul_sub_one_neg43 hω)
        (heegnerPointNeg43 hω - Point.map σ.toAlgHom (heegnerPointNeg43 hω)) =
      bcK K _ twistPointNeg43 := by
  have ht := sq_two_mul_sub_one_neg43 hω
  have hne : 2 * ω - 1 ≠ 0 := by
    intro h
    rw [h] at ht
    norm_num at ht
  have hx1 : 4 * ((-43 : ℤ) : K) * (8 * ω + 49) = -1376 * ω - 8428 := by push_cast; ring
  have hy1 : 4 * ((-43 : ℤ) : K) * (2 * ω - 1) * (2 * (-88 * ω - 303) + 1) =
      238392 * ω - 770044 := by
    push_cast; linear_combination (60544) * hω
  obtain ⟨h1, e1⟩ : ∃ h1, twistEquiv (by norm_num) ht (heegnerPointNeg43 hω) =
      Point.some (-1376 * ω - 8428) (238392 * ω - 770044) h1 :=
    ⟨_, (twistEquiv_some (D := -43) (by norm_num) ht (nonsingular_heegner_neg43 hω)).trans
      (some_eq_some hx1 hy1)⟩
  have hxs : σ.toAlgHom (8 * ω + 49) = -8 * ω + 57 := by simp [hσω, map_ofNat]; ring
  have hys : σ.toAlgHom (-88 * ω - 303) = 88 * ω - 391 := by simp [hσω, map_ofNat]; ring
  obtain ⟨hs, es⟩ : ∃ hs, Point.map σ.toAlgHom (heegnerPointNeg43 hω) =
      Point.some (W' := (curveK K).toAffine) (-8 * ω + 57) (88 * ω - 391) hs :=
    ⟨_, (Point.map_some _ (nonsingular_heegner_neg43 hω)).trans (some_eq_some hxs hys)⟩
  have hx2 : 4 * ((-43 : ℤ) : K) * (-8 * ω + 57) = 1376 * ω - 9804 := by push_cast; ring
  have hy2 : 4 * ((-43 : ℤ) : K) * (2 * ω - 1) * (2 * (88 * ω - 391) + 1) =
      238392 * ω + 531652 := by
    push_cast; linear_combination (-60544) * hω
  obtain ⟨h2, e2⟩ : ∃ h2, twistEquiv (by norm_num) ht
      (Point.some (-8 * ω + 57) (88 * ω - 391) hs) =
      Point.some (1376 * ω - 9804) (238392 * ω + 531652) h2 :=
    ⟨_, (twistEquiv_some (D := -43) (by norm_num) ht hs).trans (some_eq_some hx2 hy2)⟩
  obtain ⟨h3, e3⟩ := bcK_some (K := K) nonsingular_twistPoint_neg43'
  rw [map_sub, e1, es, e2, twistPointNeg43, e3]
  refine some_sub_some _ _ _ ?_ (ℓ := -693 / 4) ?_ ?_ ?_
  · intro h
    exact hne (by linear_combination (-1 / 1376 : K) * h)
  · simp [twistModel, Affine.negY]; ring
  · simp [twistModel, Affine.addX]; ring
  · simp [twistModel, Affine.addY, Affine.negAddY, Affine.addX, Affine.negY]; ring

end Neg43

theorem isElliptic_twistModel_neg43_zmod_three :
    ((twistModel (-43)).map (Int.castRingHom (ZMod 3))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

theorem isElliptic_twistModel_neg43_zmod_five :
    ((twistModel (-43)).map (Int.castRingHom (ZMod 5))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

/-- `#E^{(−43)}(𝔽₃) = 3`. -/
theorem card_twistModel_neg43_zmod_three :
    Nat.card ((twistModel (-43)).map (Int.castRingHom (ZMod 3))).toAffine.Point = 3 := by
  have := isElliptic_twistModel_neg43_zmod_three
  rw [card_point_zmod]; decide +kernel

/-- `#E^{(−43)}(𝔽₅) = 7`. -/
theorem card_twistModel_neg43_zmod_five :
    Nat.card ((twistModel (-43)).map (Int.castRingHom (ZMod 5))).toAffine.Point = 7 := by
  have := isElliptic_twistModel_neg43_zmod_five
  rw [card_point_zmod]; decide +kernel

/-- **`E^{(−43)}(ℚ)` is torsion-free**: `3·#E^{(−43)}(𝔽₃) = 9` and
`5·#E^{(−43)}(𝔽₅) = 35` are coprime (S51's two-prime certificate). -/
theorem torsion_twistModel_neg43_eq_bot :
    AddCommGroup.torsion ((twistModel (-43)).baseChange ℚ).toAffine.Point = ⊥ :=
  S51.torsion_eq_bot_of_coprime (twistModel (-43)) (p := 3) (q := 5)
    (by rw [Δ_twistModel]; norm_num) (by rw [Δ_twistModel]; norm_num)
    card_twistModel_neg43_zmod_three card_twistModel_neg43_zmod_five (by norm_num)

/-- **The Heegner point over `ℚ(√−43)` is not in `pE(K) + E(K)_tors`** as soon as its minus
part `twistPointNeg43` is not in `pE^{(−43)}(ℚ)`. -/
theorem heegnerPointNeg43_ne_nsmul_add_of {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]
    [DecidableEq K] [Algebra.IsQuadraticExtension ℚ K] {ω : K} (hω : ω ^ 2 = ω - 11) {p : ℕ}
    (hp : ∀ R : ((twistModel (-43)).baseChange ℚ).toAffine.Point, p • R ≠ twistPointNeg43)
    (Q T : (curveK K).toAffine.Point) (hT : IsOfFinAddOrder T) :
    p • Q + T ≠ heegnerPointNeg43 hω :=
  ne_nsmul_add_of_twistEquiv_sub (by norm_num)
    (fun h ↦ by have := h.nonneg; norm_num at this) torsion_twistModel_neg43_eq_bot
    (sq_two_mul_sub_one_neg43 hω)
    (fun σ hσt ↦ twistEquiv_heegnerPointNeg43_sub hω σ (apply_omega_eq hσt)) hp Q T hT

/-- **The Heegner point over `ℚ(√−43)` is not in `pE(K)`** as soon as its minus part
`twistPointNeg43` is not in `pE^{(−43)}(ℚ)`. -/
theorem heegnerPointNeg43_not_mem_nsmul_of {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]
    [DecidableEq K] [Algebra.IsQuadraticExtension ℚ K] {ω : K} (hω : ω ^ 2 = ω - 11) {p : ℕ}
    (hp : ∀ R : ((twistModel (-43)).baseChange ℚ).toAffine.Point, p • R ≠ twistPointNeg43)
    (Q : (curveK K).toAffine.Point) : p • Q ≠ heegnerPointNeg43 hω := by
  simpa using heegnerPointNeg43_ne_nsmul_add_of hω hp Q 0
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, one_pos, by simp⟩)

end TauTrack.Index11
