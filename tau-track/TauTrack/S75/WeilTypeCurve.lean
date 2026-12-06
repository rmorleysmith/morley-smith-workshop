import TauTrack.S75.GaussianCM

/-!
# S44's Weil-type curves `y² = x·h(x²)`: `E_i` is the genus-one member

S44 stage 5 (`docs/S44-PROGRESS.md`, script `weil_jacobian.py`) studies the genus-4 curves
`C : y² = x·h(x²)`, `deg h = 4`, with the automorphism `σ(x, y) = (−x, iy)`: `σ²` is the
hyperelliptic involution, `σ*` acts on the differentials `xᵏ dx/y` by `i, −i, i, −i`, so `ℚ(i)` acts
on `J(C)` with signature `(2, 2)` and `J(C)` is of Weil type. That computation was `[hand]`. The
`ℓ`-adic realisation of S75 (§6.4–§6.5 of the account) rests on TauCeti's complex multiplication
`[i](x, y) = (−x, ιy)` on `y² = x³ + a₄x` (`pointMap_gaussianIntCMAction_sqrtd_some`), whose Galois
conjugates are `[i]_{σι}` (`map_pointMap_gaussCM_sqrtd`). This file joins the two.

* `weilAut c (x, y) = (−x, cy)`, `onWeilCurve_weilAut`: **`σ_c` preserves `y² = x·h(x²)` for every
  `c` with `c² = −1`**; `weilAut_weilAut`: `σ_c²` is the hyperelliptic involution;
  `weilAut_neg_weilAut`: `σ_{−c} = σ_c⁻¹`.
* `onWeilCurve_iff_short`, `pointMap_gaussCM_eq_weilAut`: **`y² = x³ + a₄x` is `y² = x·h(x²)` with
  `h = t + a₄`, and on its points TauCeti's `[i]` is `σ_ι`.** The curve `E_i : y² = x³ − x` is the
  genus-one member of S44's family, and `σ` is its complex multiplication.
* `map_weilAut`, `onWeilCurve_map`: for `h` over `F` and `τ ∈ Aut(L/F)`, **`τ ∘ σ_c = σ_{τc} ∘ τ`**,
  with `τc = ±c` (`apply_eq_or_eq_neg`). An element moving `c` conjugates `σ_c` to `σ_c⁻¹`: the
  Galois law of `[i]` (`tate_gaussCM_galois`) in every genus, and on classes the swap
  `Γ_i ↦ Γ_{−i}` of §6.5.
* `mapSemilinear_weilForm`: **`σ*(xᵏ dx/y) = (−1)ᵏ c · xᵏ dx/y`** in the Kähler differentials of
  any field with such an automorphism, through TauCeti's pullback
  `KaehlerDifferential.mapSemilinear` (the map behind `Isogeny.pullbackDifferential`). At `k = 0`
  on `E_i` it is TauCeti's
  `pullbackDifferential_gaussianIntCMAction_invariantDifferential`, `[i]*ω = iω`.
* `card_even_range`, `card_odd_range`, `weilSignature`: among `k < g` the eigenvalue `c` occurs
  `⌈g/2⌉` times and `−c` occurs `⌊g/2⌋` times. TauCeti proves that `xᵏ dx/y`, `k < g`, span the
  regular differentials (`weilDifferentialFiltration_zero_eq_span_of_sq_eq`, as Weil
  differentials; the comparison with Kähler differentials is not made here), so the signature of
  `ℚ(i)` on `J(C)` is `(⌈g/2⌉, ⌊g/2⌋)`: **`(1, 0)` at `g = 1`, complex multiplication, and `(2, 2)`
  at `g = 4`, Weil type** (`weilSignature_one`, `weilSignature_four`); `p = q` iff `g` is even
  (`weilSignature_eq_iff`). The Galois element moving `c` exchanges the two eigenvalues, so it
  carries signature `(p, q)` to `(q, p)`: the Weil-type condition `p = q` is the one it preserves.

Classical: Weil (1977) for abelian varieties of Weil type; the CM type of `E_i`; hyperelliptic
curves with an automorphism of order four whose square is the hyperelliptic involution.
-/

open Polynomial

namespace TauTrack.S75

/-! ### The curve and its automorphism -/

section Points

variable {R : Type*} [CommRing R]

/-- **S44's curve `y² = x·h(x²)`**. -/
def OnWeilCurve (h : R[X]) (x y : R) : Prop :=
  y ^ 2 = x * h.eval (x ^ 2)

/-- **`σ_c(x, y) = (−x, cy)`**. -/
def weilAut (c : R) (P : R × R) : R × R :=
  (-P.1, c * P.2)

/-- **`σ_c` preserves the curve when `c² = −1`.** -/
theorem onWeilCurve_weilAut {h : R[X]} {c : R} (hc : c ^ 2 = -1) {x y : R}
    (hP : OnWeilCurve h x y) : OnWeilCurve h (weilAut c (x, y)).1 (weilAut c (x, y)).2 := by
  unfold OnWeilCurve weilAut at *
  rw [mul_pow, hc, hP, neg_sq]
  ring

/-- **`σ_c²` is the hyperelliptic involution** `(x, y) ↦ (x, −y)`. -/
theorem weilAut_weilAut {c : R} (hc : c ^ 2 = -1) (P : R × R) :
    weilAut c (weilAut c P) = (P.1, -P.2) := by
  simp only [weilAut, neg_neg, Prod.mk.injEq, true_and]
  linear_combination P.2 * hc

/-- **`σ_{−c} = σ_c⁻¹`.** -/
theorem weilAut_neg_weilAut {c : R} (hc : c ^ 2 = -1) (P : R × R) :
    weilAut (-c) (weilAut c P) = P := by
  simp only [weilAut, neg_neg]
  ext
  · rfl
  · change -c * (c * P.2) = P.2
    linear_combination -P.2 * hc

/-- **`y² = x³ + a₄x` is `y² = x·h(x²)` with `h = t + a₄`.** -/
theorem onWeilCurve_iff_short (a₄ x y : R) :
    OnWeilCurve (X + C a₄) x y ↔ y ^ 2 = x ^ 3 + a₄ * x := by
  unfold OnWeilCurve
  simp only [eval_add, eval_X, eval_C]
  constructor <;> intro h <;> linear_combination h

end Points

/-! ### `E_i` is the genus-one member -/

section Elliptic

open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) [W.IsShortNF] [W.IsElliptic]

variable [DecidableEq K] in
/-- **On points, TauCeti's `[i]` is `σ_ι`**, and the curve is `y² = x·h(x²)` with `h = t + a₄`. -/
theorem pointMap_gaussCM_eq_weilAut (ha₆ : W.a₆ = 0) {i : K} (hi : i ^ 2 = -1) {a b : K}
    (h : W.Nonsingular a b) :
    OnWeilCurve (X + C W.a₄) a b ∧
      (W.gaussianIntCMAction ha₆ i hi Zsqrtd.sqrtd).pointMap (.some a b h) =
        .some (weilAut i (a, b)).1 (weilAut i (a, b)).2 (nonsingular_neg_mul W ha₆ hi h) := by
  refine ⟨?_, pointMap_gaussianIntCMAction_sqrtd_some W ha₆ hi h⟩
  rw [onWeilCurve_iff_short]
  have he := h.1
  rw [equation_iff] at he
  simp only [a₁_of_isShortNF, a₂_of_isShortNF, a₃_of_isShortNF, ha₆] at he
  linear_combination he

/-- **`[i]*ω = iω`** (TauCeti): the CM type of `E_i` is `(1, 0)`. -/
theorem pullback_gaussCM_invariantDifferential (ha₆ : W.a₆ = 0) {i : K} (hi : i ^ 2 = -1) :
    (W.gaussianIntCMAction ha₆ i hi Zsqrtd.sqrtd).pullbackDifferential
        (Affine.invariantDifferential W) = i • Affine.invariantDifferential W := by
  rw [pullbackDifferential_gaussianIntCMAction_invariantDifferential]
  simp

end Elliptic

/-! ### Galois conjugation -/

section Galois

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- `τ` preserves the curve when `h` is defined over `F`. -/
theorem onWeilCurve_map (τ : L ≃ₐ[F] L) {h : F[X]} {x y : L}
    (hP : OnWeilCurve (h.map (algebraMap F L)) x y) :
    OnWeilCurve (h.map (algebraMap F L)) (τ x) (τ y) := by
  unfold OnWeilCurve at *
  rw [eval_map_algebraMap] at hP ⊢
  have ha : aeval (τ x ^ 2) h = τ (aeval (x ^ 2) h) := by
    rw [← map_pow]
    exact Polynomial.aeval_algHom_apply τ.toAlgHom (x ^ 2) h
  rw [ha, ← map_pow, ← map_mul, hP]

/-- **`τ ∘ σ_c = σ_{τc} ∘ τ`.** -/
theorem map_weilAut (τ : L ≃ₐ[F] L) (c : L) (P : L × L) :
    (τ (weilAut c P).1, τ (weilAut c P).2) = weilAut (τ c) (τ P.1, τ P.2) := by
  simp [weilAut]

/-- A square root of `−1` goes to itself or its negative. -/
theorem apply_eq_or_eq_neg (τ : L ≃ₐ[F] L) {c : L} (hc : c ^ 2 = -1) : τ c = c ∨ τ c = -c :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hc, map_neg, map_one])

/-- **An element moving `c` conjugates `σ_c` to `σ_c⁻¹ = σ_{−c}`.** -/
theorem map_weilAut_of_ne (τ : L ≃ₐ[F] L) {c : L} (hc : c ^ 2 = -1) (hτ : τ c ≠ c)
    (P : L × L) :
    (τ (weilAut c P).1, τ (weilAut c P).2) = weilAut (-c) (τ P.1, τ P.2) := by
  rw [map_weilAut, (apply_eq_or_eq_neg τ hc).resolve_left hτ]

end Galois

/-! ### The action on `xᵏ dx/y` -/

section Differentials

open KaehlerDifferential

variable {K A : Type*} [Field K] [Field A] [Algebra K A]

/-- **`σ*(xᵏ dx/y) = (−1)ᵏ c · xᵏ dx/y`**, for `σ x = −x`, `σ y = cy`, `c² = −1`: the pullback
`σ*(f dg) = σ(f) d(σg)` (TauCeti's `mapSemilinear`). -/
theorem mapSemilinear_weilForm (σ : A →ₐ[K] A) {x y : A} {c : K} (hc : c ^ 2 = -1)
    (hx : σ x = -x) (hy : σ y = algebraMap K A c * y) (k : ℕ) :
    mapSemilinear σ ((x ^ k * y⁻¹) • D K A x) =
      ((-1) ^ k * algebraMap K A c) • ((x ^ k * y⁻¹) • D K A x) := by
  have hc' : (algebraMap K A c) ^ 2 = -1 := by rw [← map_pow, hc, map_neg, map_one]
  have hc0 : algebraMap K A c ≠ 0 := by
    intro h0
    rw [h0] at hc'
    norm_num at hc'
  rw [mapSemilinear_smul, mapSemilinear_D, map_mul, map_pow, map_inv₀, hx, hy, map_neg, smul_neg,
    smul_smul, ← neg_smul]
  congr 1
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  · field_simp
    rw [neg_pow]
    linear_combination (-(-1) ^ k * x ^ k) * hc'

end Differentials

/-! ### The signature -/

/-- Among `k < g`, the even ones number `⌈g/2⌉`. -/
theorem card_even_range (g : ℕ) : ((Finset.range g).filter Even).card = (g + 1) / 2 := by
  induction g with
  | zero => rfl
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      obtain ⟨m, rfl⟩ := h
      omega
    · rw [ih]
      rw [Nat.not_even_iff_odd] at h
      obtain ⟨m, rfl⟩ := h
      omega

/-- Among `k < g`, the odd ones number `⌊g/2⌋`. -/
theorem card_odd_range (g : ℕ) : ((Finset.range g).filter Odd).card = g / 2 := by
  induction g with
  | zero => rfl
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      obtain ⟨m, rfl⟩ := h
      omega
    · rw [ih]
      rw [Nat.not_odd_iff_even] at h
      obtain ⟨m, rfl⟩ := h
      omega

/-- **The signature of `σ` on `xᵏ dx/y`, `k < g`**: the number of `k` with eigenvalue `c`
(`k` even) and with eigenvalue `−c` (`k` odd). -/
def weilSignature (g : ℕ) : ℕ × ℕ :=
  (((Finset.range g).filter Even).card, ((Finset.range g).filter Odd).card)

theorem weilSignature_eq (g : ℕ) : weilSignature g = ((g + 1) / 2, g / 2) := by
  rw [weilSignature, card_even_range, card_odd_range]

/-- **Genus one: `(1, 0)`**, complex multiplication (`E_i`). -/
theorem weilSignature_one : weilSignature 1 = (1, 0) := by
  rw [weilSignature_eq]

/-- **Genus four: `(2, 2)`**, Weil type (S44). -/
theorem weilSignature_four : weilSignature 4 = (2, 2) := by
  rw [weilSignature_eq]

/-- **`p = q` iff the genus is even.** -/
theorem weilSignature_eq_iff (g : ℕ) :
    (weilSignature g).1 = (weilSignature g).2 ↔ Even g := by
  rw [weilSignature_eq, Nat.even_iff]
  constructor <;> intro h <;> omega

end TauTrack.S75
