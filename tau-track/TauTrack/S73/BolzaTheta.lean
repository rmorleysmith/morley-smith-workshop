import TauTrack.S73.BolzaPeriod
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import TauTrack.Siegel.Theta

/-!
# Theta constants at Bolza's period matrix

S73 (`docs/S73-PLAN.md` §8.22). `BolzaPeriod.lean` found the period matrix
`Ω = (1/3)[[1 + 2ω, −1 + ω], [−1 + ω, 1 + 2ω]]`, `ω = √−2`, of Bolza's curve; `BolzaStabiliser.lean`
its stabiliser `GL₂(𝔽₃)`. Here the ten even theta constants `θ[a; b](Ω)`, all non-zero.

**Genus one.** `Θ c d τ = ∑_{s ∈ ℤ} exp(πiτ(s + c)² + 2πi(s + c)d)`, a rescaled `jacobiTheta₂`
(`Θ_eq_jacobiTheta₂`). For `0 ≤ c ≤ 1` the terms `s = 0, −1` are the central ones, and
`norm_Θ_sub_core_le` bounds the rest by `2r/(1 − r)`, `r = e^{−π Im τ}`.

**The split** (`θ₂_split`). At `Ω = [[α, β], [β, α]]` the coordinates `u = x₁ + x₂`,
`v = x₁ − x₂` diagonalise `xᵀΩx = τ₁(u/2)² + τ₂(v/2)²`, `τ₁ = 2(α + β)`, `τ₂ = 2(α − β)`, and
`u ≡ v (mod 2)` cuts `ℤ²` into two products (`splitEquiv`):
`θ[a; b](Ω) = Θ[c₁; d₁](τ₁) Θ[c₂; d₂](τ₂) + Θ[c₁ + ½; d₁](τ₁) Θ[c₂ + ½; d₂](τ₂)`,
`c₁ = (a₁ + a₂)/4`, `c₂ = (a₁ − a₂)/4`, `d₁ = (b₁ + b₂)/2`, `d₂ = (b₁ − b₂)/2`, for every real
characteristic. It is the index-two companion of the corpus's `siegelTheta_fromBlocks`.

**At Bolza's `Ω`.** `τ₁ = 2√−2`, `τ₂ = (4 + 2√−2)/3`, and every term is a power of
`q = e^{−π√2/24}`; `0.81 ≤ q ≤ 0.832` (`qB_ge`, `qB_le`, from `π > 3.1415`, `√2 > 1.4142` and
`eˣ ≥ 1 + x + x²/2`). In each case one leading term dominates:
* `a = (0, 0)`, any `b`: `‖θ[0; b](Ω) − 1‖ < 1/2` (`norm_θ₂_sub_one_lt`);
* `a = (1, 1)`, `b₁ = b₂`: leading term `2e^{πiτ₂/4}` (`θ₂_ne_zero₁₁`);
* `a = (1, 0)`, `b₁ = 0`: two leading terms, equal, `2e^{πi(τ₁ + τ₂)/16}` (`θ₂_ne_zero₁₀`);
* `a = (0, 1)`, `b₂ = 0`: by the swap `x₁ ↔ x₂` (`θ₂_swap`, `θ₂_ne_zero₀₁`).

**Results.** `θ₂_evenChar_ne_zero`: the ten even theta constants at `Ω` are non-zero, and
`thetaChi10_ne_zero`: `−2⁻¹⁴ ∏ θ_m(Ω)² ≠ 0`, Igusa's theta form of `χ₁₀` `[memory]` (PaperLib's
`igusaChi10` is this polynomial). `θ₂_zero_Ω`: `θ₀₀(Ω) = θ(2√−2) θ((4 + 2√−2)/3) +
θ₂(2√−2) θ₂((4 + 2√−2)/3)` with Mathlib's `jacobiTheta`. `θ₂_zero_eq_siegelTheta`: `θ[0; 0]` is the
corpus's degree-two theta series of the lattice `ℤ`, so `siegelTheta_intLattice_Ω_ne_zero`.

Reading. §8.20 showed `χ₁₀(Ω) ≠ 0` by lattices (no complex hyperbolic plane) and Igusa's zero
divisor; this is a second route, through Igusa's product formula. The shape `[[α, β], [β, α]]`
places `Ω` on the Humbert surface of discriminant `4`, whose points are `(2, 2)`-isogenous to a
product of elliptic curves `[memory]`: here `(u, v) = (z₁ + z₂, z₁ − z₂)` maps the Jacobian onto
`E_{α+β} × E_{α−β}`, `α + β = √−2`, `α − β = (2 + √−2)/3`, both with CM by `ℤ[√−2]`. The theta
arguments `τ₁, τ₂` are their doubles, of discriminant `−32`.
-/
open Complex Matrix
open scoped Real RealInnerProductSpace

namespace TauTrack.S73.BolzaTheta

/-! ## Genus one: theta with real characteristic -/

/-- The term `exp(πiτ(s + c)² + 2πi(s + c)d)`. -/
noncomputable def thTerm (c d : ℝ) (τ : ℂ) (s : ℤ) : ℂ :=
  cexp (π * I * τ * ((s : ℂ) + c) ^ 2 + 2 * π * I * ((s : ℂ) + c) * d)

/-- **The genus-one theta function with real characteristic `(c, d)`**:
`Θ[c; d](τ) = ∑_{s ∈ ℤ} exp(πiτ(s + c)² + 2πi(s + c)d)`. -/
noncomputable def Θ (c d : ℝ) (τ : ℂ) : ℂ := ∑' s : ℤ, thTerm c d τ s

/-- `Θ[c; d](τ) = e^{πiτc² + 2πicd} θ(cτ + d, τ)` termwise, with Mathlib's `jacobiTheta₂`. -/
theorem thTerm_eq (c d : ℝ) (τ : ℂ) (s : ℤ) :
    thTerm c d τ s = cexp (π * I * τ * c ^ 2 + 2 * π * I * c * d) *
      jacobiTheta₂_term s (c * τ + d) τ := by
  rw [thTerm, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

theorem hasSum_thTerm (c d : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (thTerm c d τ) (Θ c d τ) := by
  have h := ((summable_jacobiTheta₂_term_iff (c * τ + d) τ).2 hτ).mul_left
    (cexp (π * I * τ * c ^ 2 + 2 * π * I * c * d))
  have e : (fun s : ℤ => cexp (π * I * τ * c ^ 2 + 2 * π * I * c * d) *
      jacobiTheta₂_term s (c * τ + d) τ) = thTerm c d τ :=
    funext fun s => (thTerm_eq c d τ s).symm
  rw [e] at h
  exact h.hasSum

theorem Θ_eq_jacobiTheta₂ (c d : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    Θ c d τ = cexp (π * I * τ * c ^ 2 + 2 * π * I * c * d) * jacobiTheta₂ (c * τ + d) τ := by
  have h := (hasSum_jacobiTheta₂_term (c * τ + d) hτ).mul_left
    (cexp (π * I * τ * c ^ 2 + 2 * π * I * c * d))
  have e : (fun s : ℤ => cexp (π * I * τ * c ^ 2 + 2 * π * I * c * d) *
      jacobiTheta₂_term s (c * τ + d) τ) = thTerm c d τ :=
    funext fun s => (thTerm_eq c d τ s).symm
  rw [e] at h
  exact (hasSum_thTerm c d hτ).unique h

theorem norm_thTerm (c d : ℝ) (τ : ℂ) (s : ℤ) :
    ‖thTerm c d τ s‖ = Real.exp (-π * τ.im * ((s : ℝ) + c) ^ 2) := by
  rw [thTerm, Complex.norm_exp]
  congr 1
  have h : π * I * τ * ((s : ℂ) + c) ^ 2 + 2 * π * I * ((s : ℂ) + c) * d =
      ((π * ((s : ℝ) + c) ^ 2 : ℝ) : ℂ) * (I * τ) + ((2 * π * ((s : ℝ) + c) * d : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  simp
  ring

/-- Shifting the characteristic `c` by `1` reindexes the sum. -/
theorem Θ_add_one (c d : ℝ) (τ : ℂ) : Θ (c + 1) d τ = Θ c d τ := by
  rw [Θ, Θ, ← (Equiv.addRight (1 : ℤ)).tsum_eq (thTerm c d τ)]
  refine tsum_congr fun s => ?_
  simp only [thTerm, Equiv.coe_addRight]
  push_cast
  ring_nf

/-! ## The tail beyond the two central terms -/

/-- A majorant for the terms with `s ≥ 1` and `s ≤ −2`: `r^s` and `r^{−s−1}`, `r = e^{−πy}`. -/
noncomputable def tailMaj (y : ℝ) (s : ℤ) : ℝ :=
  if 1 ≤ s then Real.exp (-π * y * s) else if s ≤ -2 then Real.exp (-π * y * (-s - 1)) else 0

theorem hasSum_nat_tail {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℕ => if 1 ≤ n then r ^ n else 0) (r / (1 - r)) := by
  have h2 := hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  convert (hasSum_geometric_of_lt_one h0 h1).sub h2 using 1
  · ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp [show 1 ≤ n from hn, show n ≠ 0 by omega]
  · have : (1 - r) ≠ 0 := by linarith
    field_simp
    ring

theorem hasSum_tailMaj {y : ℝ} (hy : 0 < y) :
    HasSum (tailMaj y) (2 * Real.exp (-π * y) / (1 - Real.exp (-π * y))) := by
  set r := Real.exp (-π * y) with hr
  have h0 : 0 ≤ r := (Real.exp_pos _).le
  have h1 : r < 1 :=
    (Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos] : -π * y < 0)).trans_eq Real.exp_zero
  have hg := hasSum_nat_tail h0 h1
  have key : ∀ n : ℕ, Real.exp (-π * y * n) = r ^ n := fun n => by
    rw [hr, ← Real.exp_natCast_mul]
    ring_nf
  have hpos : HasSum (fun n : ℕ => tailMaj y n) (r / (1 - r)) := by
    convert hg using 1
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [tailMaj]
    · have h1n : (1 : ℤ) ≤ n := by exact_mod_cast hn
      simp only [tailMaj, Int.cast_natCast, h1n, show 1 ≤ n from hn, ↓reduceIte]
      exact key n
  have hneg : HasSum (fun n : ℕ => tailMaj y (-(n + 1))) (r / (1 - r)) := by
    convert hg using 1
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [tailMaj]
    · have h1n : -((n : ℤ) + 1) ≤ -2 := by omega
      have h2n : ¬ (1 : ℤ) ≤ -((n : ℤ) + 1) := by omega
      simp only [tailMaj, h2n, h1n, ↓reduceIte, show 1 ≤ n from hn]
      rw [← key]
      congr 1
      push_cast
      ring
  convert hpos.of_nat_of_neg_add_one hneg using 1
  ring

/-- **The tail bound.** For `0 ≤ c ≤ 1`, the terms other than `s = 0` and `s = −1` sum to at most
`2r/(1 − r)` in norm, `r = e^{−π Im τ}`. -/
theorem norm_Θ_sub_core_le (d : ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {τ : ℂ}
    (hτ : 0 < τ.im) :
    ‖Θ c d τ - thTerm c d τ 0 - thTerm c d τ (-1)‖ ≤
      2 * Real.exp (-π * τ.im) / (1 - Real.exp (-π * τ.im)) := by
  have hf : HasSum (fun s : ℤ => if s = 0 ∨ s = -1 then 0 else thTerm c d τ s)
      (Θ c d τ - thTerm c d τ 0 - thTerm c d τ (-1)) := by
    have h := ((hasSum_thTerm c d hτ).sub (hasSum_ite_eq (0 : ℤ) (thTerm c d τ 0))).sub
      (hasSum_ite_eq (-1 : ℤ) (thTerm c d τ (-1)))
    convert h using 1
    ext s
    by_cases h0 : s = 0
    · subst h0
      simp
    by_cases h1 : s = -1
    · subst h1
      simp
    simp [h0, h1]
  refine hf.norm_le_of_bounded (hasSum_tailMaj hτ) (fun s => ?_)
  by_cases hs : s = 0 ∨ s = -1
  · rcases hs with rfl | rfl <;> simp [tailMaj]
  simp only [hs, ↓reduceIte]
  rw [norm_thTerm]
  have hpi := Real.pi_pos
  rcases le_or_gt 1 s with h1 | h1
  · simp only [tailMaj, h1, ↓reduceIte]
    rw [Real.exp_le_exp]
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast h1
    have : (s : ℝ) ≤ ((s : ℝ) + c) ^ 2 := by nlinarith
    nlinarith [mul_pos hpi hτ]
  · have h2 : s ≤ -2 := by omega
    simp only [tailMaj, show ¬ (1 ≤ s) by omega, h2, ↓reduceIte]
    rw [Real.exp_le_exp]
    have hs2 : (s : ℝ) ≤ -2 := by exact_mod_cast h2
    have : -(s : ℝ) - 1 ≤ ((s : ℝ) + c) ^ 2 := by nlinarith
    nlinarith [mul_pos hpi hτ]

/-! ## Genus two: the split of `θ[a; b]` at `[[α, β], [β, α]]` -/

/-- The shifted lattice point `x = n + a/2`. -/
noncomputable def shiftPt (a : Fin 2 → ℝ) (n : ℤ × ℤ) : Fin 2 → ℂ :=
  ![(n.1 : ℂ) + a 0 / 2, (n.2 : ℂ) + a 1 / 2]

/-- The term `exp(πi xᵀΩx + πi x·b)` with `x = n + a/2`. -/
noncomputable def thTerm2 (a b : Fin 2 → ℝ) (Ω : Matrix (Fin 2) (Fin 2) ℂ) (n : ℤ × ℤ) : ℂ :=
  cexp (π * I * (shiftPt a n ⬝ᵥ Ω *ᵥ shiftPt a n) +
    π * I * (shiftPt a n ⬝ᵥ fun i => (b i : ℂ)))

/-- **The genus-two theta constant with characteristic `(a, b)`**:
`θ[a; b](Ω) = ∑_{n ∈ ℤ²} exp(πi (n + a/2)ᵀ Ω (n + a/2) + 2πi (n + a/2)ᵀ b/2)`. -/
noncomputable def θ₂ (a b : Fin 2 → ℝ) (Ω : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ∑' n : ℤ × ℤ, thTerm2 a b Ω n

/-- `ℤ² = ℤ² ⊔ ℤ²` by the parity of `n₁ + n₂`: `(s, t) ↦ (s + t, s − t)` on the even part and
`(s, t) ↦ (s + t + 1, s − t)` on the odd part. -/
def splitEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | .inl p => (p.1 + p.2, p.1 - p.2)
    | .inr p => (p.1 + p.2 + 1, p.1 - p.2)
  invFun n := if (n.1 + n.2) % 2 = 0 then .inl ((n.1 + n.2) / 2, (n.1 - n.2) / 2)
    else .inr ((n.1 + n.2 - 1) / 2, (n.1 - n.2 - 1) / 2)
  left_inv := by
    rintro (⟨s, t⟩ | ⟨s, t⟩)
    · have h : (s + t + (s - t)) % 2 = 0 := by omega
      simp only [h, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq]
      omega
    · have h : ¬ (s + t + 1 + (s - t)) % 2 = 0 := by omega
      simp only [h, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq]
      omega
  right_inv := by
    rintro ⟨n₁, n₂⟩
    by_cases h : (n₁ + n₂) % 2 = 0
    · simp only [h, ↓reduceIte, Prod.mk.injEq]
      omega
    · simp only [h, ↓reduceIte, Prod.mk.injEq]
      omega

/-- **The split.** At `Ω = [[α, β], [β, α]]`, with `τ₁ = 2(α + β)`, `τ₂ = 2(α − β)`,
`c₁ = (a₁ + a₂)/4`, `c₂ = (a₁ − a₂)/4`, `d₁ = (b₁ + b₂)/2`, `d₂ = (b₁ − b₂)/2`:
`θ[a; b](Ω) = Θ[c₁; d₁](τ₁) Θ[c₂; d₂](τ₂) + Θ[c₁ + ½; d₁](τ₁) Θ[c₂ + ½; d₂](τ₂)`.
In the coordinates `u = x₁ + x₂`, `v = x₁ − x₂` the form `xᵀΩx` is `τ₁(u/2)² + τ₂(v/2)²`, and
`u ≡ v (mod 2)` splits `ℤ²` into two products. -/
theorem hasSum_θ₂_split (a b : Fin 2 → ℝ) (α β : ℂ) (h₁ : 0 < (2 * (α + β)).im)
    (h₂ : 0 < (2 * (α - β)).im) :
    HasSum (thTerm2 a b !![α, β; β, α])
      (Θ ((a 0 + a 1) / 4) ((b 0 + b 1) / 2) (2 * (α + β)) *
          Θ ((a 0 - a 1) / 4) ((b 0 - b 1) / 2) (2 * (α - β)) +
        Θ ((a 0 + a 1) / 4 + 1 / 2) ((b 0 + b 1) / 2) (2 * (α + β)) *
          Θ ((a 0 - a 1) / 4 + 1 / 2) ((b 0 - b 1) / 2) (2 * (α - β))) := by
  rw [← splitEquiv.hasSum_iff]
  apply HasSum.sum
  · have hX := hasSum_thTerm ((a 0 + a 1) / 4) ((b 0 + b 1) / 2) h₁
    have hY := hasSum_thTerm ((a 0 - a 1) / 4) ((b 0 - b 1) / 2) h₂
    convert hX.mul hY (summable_mul_of_summable_norm hX.summable.norm hY.summable.norm)
      using 1
    ext ⟨s, t⟩
    simp only [Function.comp, splitEquiv, Equiv.coe_fn_mk, thTerm2, thTerm, shiftPt,
      ← Complex.exp_add]
    congr 1
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  · have hX := hasSum_thTerm ((a 0 + a 1) / 4 + 1 / 2) ((b 0 + b 1) / 2) h₁
    have hY := hasSum_thTerm ((a 0 - a 1) / 4 + 1 / 2) ((b 0 - b 1) / 2) h₂
    convert hX.mul hY (summable_mul_of_summable_norm hX.summable.norm hY.summable.norm)
      using 1
    ext ⟨s, t⟩
    simp only [Function.comp, splitEquiv, Equiv.coe_fn_mk, thTerm2, thTerm, shiftPt,
      ← Complex.exp_add]
    congr 1
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring

theorem θ₂_split (a b : Fin 2 → ℝ) (α β : ℂ) (h₁ : 0 < (2 * (α + β)).im)
    (h₂ : 0 < (2 * (α - β)).im) :
    θ₂ a b !![α, β; β, α] =
      Θ ((a 0 + a 1) / 4) ((b 0 + b 1) / 2) (2 * (α + β)) *
          Θ ((a 0 - a 1) / 4) ((b 0 - b 1) / 2) (2 * (α - β)) +
        Θ ((a 0 + a 1) / 4 + 1 / 2) ((b 0 + b 1) / 2) (2 * (α + β)) *
          Θ ((a 0 - a 1) / 4 + 1 / 2) ((b 0 - b 1) / 2) (2 * (α - β)) :=
  (hasSum_θ₂_split a b α β h₁ h₂).tsum_eq

/-- Swapping the coordinates: at `[[α, β], [β, α]]`, `θ[a₂ a₁; b₂ b₁] = θ[a₁ a₂; b₁ b₂]`. -/
theorem θ₂_swap (a b : Fin 2 → ℝ) (α β : ℂ) :
    θ₂ ![a 1, a 0] ![b 1, b 0] !![α, β; β, α] = θ₂ a b !![α, β; β, α] := by
  rw [θ₂, θ₂, ← (Equiv.prodComm ℤ ℤ).tsum_eq (thTerm2 a b _)]
  refine tsum_congr fun n => ?_
  simp only [thTerm2, shiftPt, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  refine congrArg cexp ?_
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-! ## Bounds by the central terms -/

/-- The tail constant `T(τ) = 2r/(1 − r)`, `r = e^{−π Im τ}`. -/
noncomputable def tailC (τ : ℂ) : ℝ :=
  2 * Real.exp (-π * τ.im) / (1 - Real.exp (-π * τ.im))

theorem norm_Θ_sub_t0_le (d : ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖Θ c d τ - thTerm c d τ 0‖ ≤ ‖thTerm c d τ (-1)‖ + tailC τ := by
  have h := norm_Θ_sub_core_le d hc0 hc1 hτ
  calc ‖Θ c d τ - thTerm c d τ 0‖
      = ‖(Θ c d τ - thTerm c d τ 0 - thTerm c d τ (-1)) + thTerm c d τ (-1)‖ := by ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (by rw [tailC]; linarith)

theorem norm_Θ_sub_tm1_le (d : ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {τ : ℂ}
    (hτ : 0 < τ.im) :
    ‖Θ c d τ - thTerm c d τ (-1)‖ ≤ ‖thTerm c d τ 0‖ + tailC τ := by
  have h := norm_Θ_sub_core_le d hc0 hc1 hτ
  calc ‖Θ c d τ - thTerm c d τ (-1)‖
      = ‖(Θ c d τ - thTerm c d τ 0 - thTerm c d τ (-1)) + thTerm c d τ 0‖ := by ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (by rw [tailC]; linarith)

theorem norm_Θ_le (d : ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖Θ c d τ‖ ≤ ‖thTerm c d τ 0‖ + ‖thTerm c d τ (-1)‖ + tailC τ := by
  have h := norm_Θ_sub_t0_le d hc0 hc1 hτ
  calc ‖Θ c d τ‖ = ‖(Θ c d τ - thTerm c d τ 0) + thTerm c d τ 0‖ := by ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- `‖XY − LM‖ ≤ e_X (m_M + e_Y) + m_L e_Y`. -/
theorem norm_mul_sub_mul_le {X Y L M : ℂ} {eX eY mL mM : ℝ} (hX : ‖X - L‖ ≤ eX)
    (hL : ‖L‖ ≤ mL) (hY : ‖Y - M‖ ≤ eY) (hM : ‖M‖ ≤ mM) :
    ‖X * Y - L * M‖ ≤ eX * (mM + eY) + mL * eY := by
  have hYn : ‖Y‖ ≤ mM + eY := by
    calc ‖Y‖ = ‖(Y - M) + M‖ := by ring_nf
      _ ≤ ‖Y - M‖ + ‖M‖ := norm_add_le _ _
      _ ≤ mM + eY := by linarith
  have heX : 0 ≤ eX := (norm_nonneg _).trans hX
  calc ‖X * Y - L * M‖ = ‖(X - L) * Y + L * (Y - M)‖ := by ring_nf
    _ ≤ ‖X - L‖ * ‖Y‖ + ‖L‖ * ‖Y - M‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ eX * (mM + eY) + mL * eY := by
        gcongr
        exact (norm_nonneg _).trans hL

/-! ## Bolza's period matrix -/

/-- `Ω = [[α₀, β₀], [β₀, α₀]]` with `α₀ = (1 + 2ω)/3`, `β₀ = (−1 + ω)/3`, `ω = i√2`. -/
noncomputable def α₀ : ℂ := (1 + 2 * BolzaPeriod.ω) / 3

noncomputable def β₀ : ℂ := (-1 + BolzaPeriod.ω) / 3

theorem Ω_eq : BolzaPeriod.Ω = !![α₀, β₀; β₀, α₀] := rfl

/-- `y = 2√2/3`: `Im τ₂ = y`, `Im τ₁ = 3y`. -/
noncomputable def yB : ℝ := 2 * Real.sqrt 2 / 3

theorem yB_pos : 0 < yB := by
  unfold yB
  positivity

/-- `τ₁ = 2(α₀ + β₀) = 2ω = 2√−2`. -/
theorem τ₁_eq : 2 * (α₀ + β₀) = 2 * BolzaPeriod.ω := by
  simp only [α₀, β₀]
  ring

/-- `τ₂ = 2(α₀ − β₀) = (4 + 2ω)/3`. -/
theorem τ₂_eq : 2 * (α₀ - β₀) = (4 + 2 * BolzaPeriod.ω) / 3 := by
  simp only [α₀, β₀]
  ring

theorem im_τ₁ : (2 * (α₀ + β₀)).im = 3 * yB := by
  rw [τ₁_eq, yB]
  simp [BolzaPeriod.ω_im]
  ring

theorem im_τ₂ : (2 * (α₀ - β₀)).im = yB := by
  rw [τ₂_eq, yB]
  simp [BolzaPeriod.ω_im]

theorem im_τ₁_pos : 0 < (2 * (α₀ + β₀)).im := by
  rw [im_τ₁]
  linarith [yB_pos]

theorem im_τ₂_pos : 0 < (2 * (α₀ - β₀)).im := by
  rw [im_τ₂]
  exact yB_pos

/-- `q = e^{−πy/16} = e^{−π√2/24}`: every term at `Ω` is a power of `q`. -/
noncomputable def qB : ℝ := Real.exp (-π * yB / 16)

theorem qB_pos : 0 < qB := Real.exp_pos _

theorem exp_eq_qB_pow (x : ℝ) (k : ℕ) (hk : 16 * x = k) :
    Real.exp (-π * yB * x) = qB ^ k := by
  rw [qB, ← Real.exp_natCast_mul]
  congr 1
  have hx : x = k / 16 := by linarith
  rw [hx]
  ring

theorem norm_thTerm_τ₂ (c d : ℝ) (s : ℤ) (k : ℕ) (hk : 16 * ((s : ℝ) + c) ^ 2 = k) :
    ‖thTerm c d (2 * (α₀ - β₀)) s‖ = qB ^ k := by
  rw [norm_thTerm, im_τ₂]
  exact exp_eq_qB_pow _ k hk

theorem norm_thTerm_τ₁ (c d : ℝ) (s : ℤ) (k : ℕ) (hk : 48 * ((s : ℝ) + c) ^ 2 = k) :
    ‖thTerm c d (2 * (α₀ + β₀)) s‖ = qB ^ k := by
  rw [norm_thTerm, im_τ₁, show -π * (3 * yB) * ((s : ℝ) + c) ^ 2 =
    -π * yB * (3 * ((s : ℝ) + c) ^ 2) by ring]
  exact exp_eq_qB_pow _ k (by linarith)

theorem sqrt_two_gt : (1.4142 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem sqrt_two_lt : Real.sqrt 2 < 1.4143 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- `q ≤ 0.832` (`q = 0.83100…`), from `e^x ≥ 1 + x + x²/2`. -/
theorem qB_le : qB ≤ 0.832 := by
  have hx : (0.1851 : ℝ) ≤ π * yB / 16 := by
    unfold yB
    nlinarith [Real.pi_gt_d4, sqrt_two_gt, mul_pos (sub_pos.2 Real.pi_gt_d4)
      (sub_pos.2 sqrt_two_gt)]
  have hq := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ π * yB / 16)
  rw [qB, show -π * yB / 16 = -(π * yB / 16) by ring, Real.exp_neg,
    inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  nlinarith

/-- `q ≥ 0.81`, from `e^{−x} ≥ 1 − x`. -/
theorem qB_ge : 0.81 ≤ qB := by
  have hx : π * yB / 16 ≤ 0.1852 := by
    unfold yB
    nlinarith [Real.pi_lt_d4, sqrt_two_lt, Real.pi_pos, Real.sqrt_nonneg 2,
      mul_pos (sub_pos.2 Real.pi_lt_d4) (sub_pos.2 sqrt_two_lt)]
  have h := Real.add_one_le_exp (-(π * yB / 16))
  rw [qB, show -π * yB / 16 = -(π * yB / 16) by ring]
  linarith

theorem qB_pow_le (n : ℕ) : qB ^ n ≤ 0.832 ^ n := pow_le_pow_left₀ qB_pos.le qB_le n

theorem tailC_τ₂_le : tailC (2 * (α₀ - β₀)) ≤ 0.112 := by
  rw [tailC, im_τ₂, show -π * yB = -π * yB * 1 by ring, exp_eq_qB_pow 1 16 (by norm_num)]
  have h := (qB_pow_le 16).trans (by norm_num : (0.832 : ℝ) ^ 16 ≤ 0.0528)
  have h0 := pow_pos qB_pos 16
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem tailC_τ₁_le : tailC (2 * (α₀ + β₀)) ≤ 0.0003 := by
  rw [tailC, im_τ₁, show -π * (3 * yB) = -π * yB * 3 by ring,
    exp_eq_qB_pow 3 48 (by norm_num)]
  have h := (qB_pow_le 48).trans (by norm_num : (0.832 : ℝ) ^ 48 ≤ 0.000147)
  have h0 := pow_pos qB_pos 48
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-! ## The factors at `τ₁ = 2√−2` and `τ₂ = (4 + 2√−2)/3` -/

theorem thTerm_zero_zero (d : ℝ) (τ : ℂ) : thTerm 0 d τ 0 = 1 := by
  simp [thTerm]

theorem thTerm_one_neg_one (d : ℝ) (τ : ℂ) : thTerm 1 d τ (-1) = 1 := by
  simp [thTerm]

theorem thTerm_half_neg_one (τ : ℂ) : thTerm (1 / 2) 0 τ (-1) = thTerm (1 / 2) 0 τ 0 := by
  simp only [thTerm]
  congr 1
  push_cast
  ring

theorem bd₁_zero (d : ℝ) : ‖Θ 0 d (2 * (α₀ + β₀)) - 1‖ ≤ 0.000447 := by
  have h := norm_Θ_sub_t0_le d le_rfl zero_le_one im_τ₁_pos
  rw [thTerm_zero_zero, norm_thTerm_τ₁ 0 d (-1) 48 (by norm_num)] at h
  have := (qB_pow_le 48).trans (by norm_num : (0.832 : ℝ) ^ 48 ≤ 0.000147)
  linarith [tailC_τ₁_le]

theorem bd₁_one (d : ℝ) : ‖Θ 1 d (2 * (α₀ + β₀)) - 1‖ ≤ 0.000447 := by
  have h := norm_Θ_sub_tm1_le d zero_le_one le_rfl im_τ₁_pos
  rw [thTerm_one_neg_one, norm_thTerm_τ₁ 1 d 0 48 (by norm_num)] at h
  have := (qB_pow_le 48).trans (by norm_num : (0.832 : ℝ) ^ 48 ≤ 0.000147)
  linarith [tailC_τ₁_le]

theorem bd₁_half (d : ℝ) : ‖Θ (1 / 2) d (2 * (α₀ + β₀))‖ ≤ 0.2223 := by
  have h := norm_Θ_le d (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) im_τ₁_pos
  rw [norm_thTerm_τ₁ (1 / 2) d 0 12 (by norm_num),
    norm_thTerm_τ₁ (1 / 2) d (-1) 12 (by norm_num)] at h
  have := (qB_pow_le 12).trans (by norm_num : (0.832 : ℝ) ^ 12 ≤ 0.111)
  linarith [tailC_τ₁_le]

theorem bd₁_quarter (d : ℝ) :
    ‖Θ (1 / 4) d (2 * (α₀ + β₀)) - thTerm (1 / 4) d (2 * (α₀ + β₀)) 0‖ ≤ 0.0074 := by
  have h := norm_Θ_sub_t0_le d (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) im_τ₁_pos
  rw [norm_thTerm_τ₁ (1 / 4) d (-1) 27 (by norm_num)] at h
  have := (qB_pow_le 27).trans (by norm_num : (0.832 : ℝ) ^ 27 ≤ 0.0071)
  linarith [tailC_τ₁_le]

theorem bd₁_threeQuarter (d : ℝ) :
    ‖Θ (3 / 4) d (2 * (α₀ + β₀)) - thTerm (3 / 4) d (2 * (α₀ + β₀)) (-1)‖ ≤ 0.0074 := by
  have h := norm_Θ_sub_tm1_le d (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num) im_τ₁_pos
  rw [norm_thTerm_τ₁ (3 / 4) d 0 27 (by norm_num)] at h
  have := (qB_pow_le 27).trans (by norm_num : (0.832 : ℝ) ^ 27 ≤ 0.0071)
  linarith [tailC_τ₁_le]

theorem bd₂_zero (d : ℝ) : ‖Θ 0 d (2 * (α₀ - β₀)) - 1‖ ≤ 0.1648 := by
  have h := norm_Θ_sub_t0_le d le_rfl zero_le_one im_τ₂_pos
  rw [thTerm_zero_zero, norm_thTerm_τ₂ 0 d (-1) 16 (by norm_num)] at h
  have := (qB_pow_le 16).trans (by norm_num : (0.832 : ℝ) ^ 16 ≤ 0.0528)
  linarith [tailC_τ₂_le]

theorem bd₂_half (d : ℝ) : ‖Θ (1 / 2) d (2 * (α₀ - β₀))‖ ≤ 1.072 := by
  have h := norm_Θ_le d (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) im_τ₂_pos
  rw [norm_thTerm_τ₂ (1 / 2) d 0 4 (by norm_num),
    norm_thTerm_τ₂ (1 / 2) d (-1) 4 (by norm_num)] at h
  have := (qB_pow_le 4).trans (by norm_num : (0.832 : ℝ) ^ 4 ≤ 0.48)
  linarith [tailC_τ₂_le]

theorem bd₂_half_zero :
    ‖Θ (1 / 2) 0 (2 * (α₀ - β₀)) - 2 * thTerm (1 / 2) 0 (2 * (α₀ - β₀)) 0‖ ≤ 0.112 := by
  have h := norm_Θ_sub_core_le 0 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) im_τ₂_pos
  rw [thTerm_half_neg_one, sub_sub, ← two_mul] at h
  exact h.trans tailC_τ₂_le

theorem bd₂_quarter (d : ℝ) :
    ‖Θ (1 / 4) d (2 * (α₀ - β₀)) - thTerm (1 / 4) d (2 * (α₀ - β₀)) 0‖ ≤ 0.304 := by
  have h := norm_Θ_sub_t0_le d (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) im_τ₂_pos
  rw [norm_thTerm_τ₂ (1 / 4) d (-1) 9 (by norm_num)] at h
  have := (qB_pow_le 9).trans (by norm_num : (0.832 : ℝ) ^ 9 ≤ 0.192)
  linarith [tailC_τ₂_le]

theorem bd₂_threeQuarter (d : ℝ) :
    ‖Θ (3 / 4) d (2 * (α₀ - β₀)) - thTerm (3 / 4) d (2 * (α₀ - β₀)) (-1)‖ ≤ 0.304 := by
  have h := norm_Θ_sub_tm1_le d (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num) im_τ₂_pos
  rw [norm_thTerm_τ₂ (3 / 4) d 0 9 (by norm_num)] at h
  have := (qB_pow_le 9).trans (by norm_num : (0.832 : ℝ) ^ 9 ≤ 0.192)
  linarith [tailC_τ₂_le]

theorem qB_pow_four_ge : (0.43 : ℝ) ≤ qB ^ 4 :=
  (by norm_num : (0.43 : ℝ) ≤ 0.81 ^ 4).trans (pow_le_pow_left₀ (by norm_num) qB_ge 4)

/-! ## The four cases -/

theorem ne_zero_of_norm_sub_lt {E ℓ : ℂ} (h : ‖E - ℓ‖ < ‖ℓ‖) : E ≠ 0 := by
  rintro rfl
  simp at h

/-- `a = (0, 0)`: the leading term is `1`. -/
theorem case₀₀ (d₁ d₂ : ℝ) :
    ‖Θ 0 d₁ (2 * (α₀ + β₀)) * Θ 0 d₂ (2 * (α₀ - β₀)) +
      Θ (1 / 2) d₁ (2 * (α₀ + β₀)) * Θ (1 / 2) d₂ (2 * (α₀ - β₀)) - 1‖ < 1 / 2 := by
  have h1 := norm_mul_sub_mul_le (bd₁_zero d₁) (by simp : ‖(1 : ℂ)‖ ≤ 1) (bd₂_zero d₂)
    (by simp : ‖(1 : ℂ)‖ ≤ 1)
  have h2 : ‖Θ (1 / 2) d₁ (2 * (α₀ + β₀)) * Θ (1 / 2) d₂ (2 * (α₀ - β₀))‖ ≤ 0.2223 * 1.072 := by
    rw [norm_mul]
    exact mul_le_mul (bd₁_half d₁) (bd₂_half d₂) (norm_nonneg _) (by norm_num)
  calc _ = ‖(Θ 0 d₁ (2 * (α₀ + β₀)) * Θ 0 d₂ (2 * (α₀ - β₀)) - 1 * 1) +
        Θ (1 / 2) d₁ (2 * (α₀ + β₀)) * Θ (1 / 2) d₂ (2 * (α₀ - β₀))‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ < 1 / 2 := by norm_num at h1 h2 ⊢; linarith

/-- `a = (1, 1)`, `b₁ = b₂`: the leading term is `2e^{πiτ₂/4}`. -/
theorem case₁₁ (d₁ : ℝ) :
    ‖Θ (1 / 2) d₁ (2 * (α₀ + β₀)) * Θ 0 0 (2 * (α₀ - β₀)) +
        Θ 1 d₁ (2 * (α₀ + β₀)) * Θ (1 / 2) 0 (2 * (α₀ - β₀)) -
        2 * thTerm (1 / 2) 0 (2 * (α₀ - β₀)) 0‖ <
      ‖2 * thTerm (1 / 2) 0 (2 * (α₀ - β₀)) 0‖ := by
  have hℓ : ‖2 * thTerm (1 / 2) 0 (2 * (α₀ - β₀)) 0‖ = 2 * qB ^ 4 := by
    rw [norm_mul, norm_thTerm_τ₂ (1 / 2) 0 0 4 (by norm_num)]
    simp
  have hq := (qB_pow_le 4).trans (by norm_num : (0.832 : ℝ) ^ 4 ≤ 0.48)
  have h1 := norm_mul_sub_mul_le (bd₁_one d₁) (by simp : ‖(1 : ℂ)‖ ≤ 1) bd₂_half_zero
    (by rw [hℓ]; linarith : ‖2 * thTerm (1 / 2) 0 (2 * (α₀ - β₀)) 0‖ ≤ 0.96)
  have hY : ‖Θ 0 0 (2 * (α₀ - β₀))‖ ≤ 1.1648 := by
    have := bd₂_zero 0
    calc ‖Θ 0 0 (2 * (α₀ - β₀))‖ = ‖(Θ 0 0 (2 * (α₀ - β₀)) - 1) + 1‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ 1.1648 := by simp; linarith
  have h2 : ‖Θ (1 / 2) d₁ (2 * (α₀ + β₀)) * Θ 0 0 (2 * (α₀ - β₀))‖ ≤ 0.2223 * 1.1648 := by
    rw [norm_mul]
    exact mul_le_mul (bd₁_half d₁) hY (norm_nonneg _) (by norm_num)
  rw [hℓ]
  calc _ = ‖Θ (1 / 2) d₁ (2 * (α₀ + β₀)) * Θ 0 0 (2 * (α₀ - β₀)) +
        (Θ 1 d₁ (2 * (α₀ + β₀)) * Θ (1 / 2) 0 (2 * (α₀ - β₀)) -
          1 * (2 * thTerm (1 / 2) 0 (2 * (α₀ - β₀)) 0))‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ < 2 * qB ^ 4 := by norm_num at h1 h2 ⊢; linarith [qB_pow_four_ge]

/-- The two leading terms of `a = (1, 0)` agree when `d₁ + d₂ = 0`. -/
theorem lead₁₀ (d : ℝ) :
    thTerm (3 / 4) d (2 * (α₀ + β₀)) (-1) * thTerm (3 / 4) (-d) (2 * (α₀ - β₀)) (-1) =
      thTerm (1 / 4) d (2 * (α₀ + β₀)) 0 * thTerm (1 / 4) (-d) (2 * (α₀ - β₀)) 0 := by
  simp only [thTerm, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `a = (1, 0)`, `b₁ = 0`: the leading term is `2e^{πi(τ₁ + τ₂)/16}`. -/
theorem case₁₀ (d : ℝ) :
    ‖Θ (1 / 4) d (2 * (α₀ + β₀)) * Θ (1 / 4) (-d) (2 * (α₀ - β₀)) +
        Θ (3 / 4) d (2 * (α₀ + β₀)) * Θ (3 / 4) (-d) (2 * (α₀ - β₀)) -
        2 * (thTerm (1 / 4) d (2 * (α₀ + β₀)) 0 * thTerm (1 / 4) (-d) (2 * (α₀ - β₀)) 0)‖ <
      ‖2 * (thTerm (1 / 4) d (2 * (α₀ + β₀)) 0 * thTerm (1 / 4) (-d) (2 * (α₀ - β₀)) 0)‖ := by
  have nA₁ := norm_thTerm_τ₁ (1 / 4) d 0 3 (by norm_num)
  have nA₂ := norm_thTerm_τ₂ (1 / 4) (-d) 0 1 (by norm_num)
  have nB₁ := norm_thTerm_τ₁ (3 / 4) d (-1) 3 (by norm_num)
  have nB₂ := norm_thTerm_τ₂ (3 / 4) (-d) (-1) 1 (by norm_num)
  have hq1 := (qB_pow_le 1).trans (by norm_num : (0.832 : ℝ) ^ 1 ≤ 0.832)
  have hq3 := (qB_pow_le 3).trans (by norm_num : (0.832 : ℝ) ^ 3 ≤ 0.576)
  have h1 := norm_mul_sub_mul_le (bd₁_quarter d) (nA₁.le.trans hq3) (bd₂_quarter (-d))
    (nA₂.le.trans hq1)
  have h2 := norm_mul_sub_mul_le (bd₁_threeQuarter d) (nB₁.le.trans hq3)
    (bd₂_threeQuarter (-d)) (nB₂.le.trans hq1)
  have hℓ : ‖2 * (thTerm (1 / 4) d (2 * (α₀ + β₀)) 0 *
      thTerm (1 / 4) (-d) (2 * (α₀ - β₀)) 0)‖ = 2 * qB ^ 4 := by
    rw [norm_mul, norm_mul, nA₁, nA₂]
    simp
    ring
  rw [hℓ]
  calc _ = ‖(Θ (1 / 4) d (2 * (α₀ + β₀)) * Θ (1 / 4) (-d) (2 * (α₀ - β₀)) -
          thTerm (1 / 4) d (2 * (α₀ + β₀)) 0 * thTerm (1 / 4) (-d) (2 * (α₀ - β₀)) 0) +
        (Θ (3 / 4) d (2 * (α₀ + β₀)) * Θ (3 / 4) (-d) (2 * (α₀ - β₀)) -
          thTerm (3 / 4) d (2 * (α₀ + β₀)) (-1) * thTerm (3 / 4) (-d) (2 * (α₀ - β₀)) (-1))‖ := by
        rw [lead₁₀]
        ring_nf
    _ ≤ _ := norm_add_le _ _
    _ < 2 * qB ^ 4 := by norm_num at h1 h2 ⊢; linarith [qB_pow_four_ge]

/-! ## The ten even theta constants at `Ω` -/

/-- **`a = (0, 0)`: `‖θ[0; b](Ω) − 1‖ < 1/2` for every real `b`.** -/
theorem norm_θ₂_sub_one_lt {a : Fin 2 → ℝ} (b : Fin 2 → ℝ) (ha0 : a 0 = 0) (ha1 : a 1 = 0) :
    ‖θ₂ a b BolzaPeriod.Ω - 1‖ < 1 / 2 := by
  rw [Ω_eq, θ₂_split a b α₀ β₀ im_τ₁_pos im_τ₂_pos]
  have h₁ : (a 0 + a 1) / 4 = 0 := by rw [ha0, ha1]; norm_num
  have h₂ : (a 0 - a 1) / 4 = 0 := by rw [ha0, ha1]; norm_num
  rw [h₁, h₂, zero_add]
  exact case₀₀ _ _

theorem θ₂_ne_zero₀₀ {a : Fin 2 → ℝ} (b : Fin 2 → ℝ) (ha0 : a 0 = 0) (ha1 : a 1 = 0) :
    θ₂ a b BolzaPeriod.Ω ≠ 0 := by
  intro h
  have := norm_θ₂_sub_one_lt b ha0 ha1
  rw [h] at this
  norm_num at this

/-- **`a = (1, 1)`, `b₁ = b₂`.** -/
theorem θ₂_ne_zero₁₁ {a b : Fin 2 → ℝ} (ha0 : a 0 = 1) (ha1 : a 1 = 1) (hb : b 0 = b 1) :
    θ₂ a b BolzaPeriod.Ω ≠ 0 := by
  rw [Ω_eq, θ₂_split a b α₀ β₀ im_τ₁_pos im_τ₂_pos]
  have h₁ : (a 0 + a 1) / 4 = 1 / 2 := by rw [ha0, ha1]; norm_num
  have h₂ : (a 0 - a 1) / 4 = 0 := by rw [ha0, ha1]; norm_num
  have h₃ : (b 0 - b 1) / 2 = 0 := by rw [hb]; ring
  rw [h₁, h₂, h₃, add_halves, zero_add]
  exact ne_zero_of_norm_sub_lt (case₁₁ _)

/-- **`a = (1, 0)`, `b₁ = 0`.** -/
theorem θ₂_ne_zero₁₀ {a b : Fin 2 → ℝ} (ha0 : a 0 = 1) (ha1 : a 1 = 0) (hb : b 0 = 0) :
    θ₂ a b BolzaPeriod.Ω ≠ 0 := by
  rw [Ω_eq, θ₂_split a b α₀ β₀ im_τ₁_pos im_τ₂_pos]
  have h₁ : (a 0 + a 1) / 4 = 1 / 4 := by rw [ha0, ha1]; norm_num
  have h₂ : (a 0 - a 1) / 4 = 1 / 4 := by rw [ha0, ha1]; norm_num
  have h₃ : (b 0 - b 1) / 2 = -((b 0 + b 1) / 2) := by rw [hb]; ring
  rw [h₁, h₂, h₃, show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num]
  exact ne_zero_of_norm_sub_lt (case₁₀ _)

/-- **`a = (0, 1)`, `b₂ = 0`**, by the swap `x₁ ↔ x₂`. -/
theorem θ₂_ne_zero₀₁ {a b : Fin 2 → ℝ} (ha0 : a 0 = 0) (ha1 : a 1 = 1) (hb : b 1 = 0) :
    θ₂ a b BolzaPeriod.Ω ≠ 0 := by
  have e := θ₂_swap ![a 1, a 0] ![b 1, b 0] α₀ β₀
  have ea : ![![a 1, a 0] 1, ![a 1, a 0] 0] = a := by
    ext i
    fin_cases i <;> rfl
  have eb : ![![b 1, b 0] 1, ![b 1, b 0] 0] = b := by
    ext i
    fin_cases i <;> rfl
  rw [ea, eb] at e
  rw [Ω_eq, e, ← Ω_eq]
  exact θ₂_ne_zero₁₀ (by simp [ha1]) (by simp [ha0]) (by simp [hb])

/-! ## The ten even characteristics and the theta form of `χ₁₀` -/

/-- The ten even characteristics `(a, b) ∈ {0, 1}² × {0, 1}²` (`a₁b₁ + a₂b₂` even). -/
def evenChar : Fin 10 → (Fin 2 → Fin 2) × (Fin 2 → Fin 2) :=
  ![(![0, 0], ![0, 0]), (![0, 0], ![1, 0]), (![0, 0], ![0, 1]), (![0, 0], ![1, 1]),
    (![1, 0], ![0, 0]), (![1, 0], ![0, 1]), (![0, 1], ![0, 0]), (![0, 1], ![1, 0]),
    (![1, 1], ![0, 0]), (![1, 1], ![1, 1])]

theorem evenChar_injective : Function.Injective evenChar := by decide

/-- `evenChar` lists exactly the even characteristics. -/
theorem exists_evenChar_iff (m : (Fin 2 → Fin 2) × (Fin 2 → Fin 2)) :
    (∃ i, evenChar i = m) ↔
      ((m.1 0).val * (m.2 0).val + (m.1 1).val * (m.2 1).val) % 2 = 0 := by
  revert m
  decide

/-- A characteristic in `{0, 1}²` as a real vector. -/
def toR (a : Fin 2 → Fin 2) : Fin 2 → ℝ := fun i => ((a i : ℕ) : ℝ)

/-- **The ten even theta constants at `Ω` are non-zero.** -/
theorem θ₂_evenChar_ne_zero (i : Fin 10) :
    θ₂ (toR (evenChar i).1) (toR (evenChar i).2) BolzaPeriod.Ω ≠ 0 := by
  fin_cases i
  · exact θ₂_ne_zero₀₀ _ (by simp [toR, evenChar]) (by simp [toR, evenChar])
  · exact θ₂_ne_zero₀₀ _ (by simp [toR, evenChar]) (by simp [toR, evenChar])
  · exact θ₂_ne_zero₀₀ _ (by simp [toR, evenChar]) (by simp [toR, evenChar])
  · exact θ₂_ne_zero₀₀ _ (by simp [toR, evenChar]) (by simp [toR, evenChar])
  · exact θ₂_ne_zero₁₀ (by simp [toR, evenChar]) (by simp [toR, evenChar])
      (by simp [toR, evenChar])
  · exact θ₂_ne_zero₁₀ (by simp [toR, evenChar]) (by simp [toR, evenChar])
      (by simp [toR, evenChar])
  · exact θ₂_ne_zero₀₁ (by simp [toR, evenChar]) (by simp [toR, evenChar])
      (by simp [toR, evenChar])
  · exact θ₂_ne_zero₀₁ (by simp [toR, evenChar]) (by simp [toR, evenChar])
      (by simp [toR, evenChar])
  · exact θ₂_ne_zero₁₁ (by simp [toR, evenChar]) (by simp [toR, evenChar])
      (by simp [toR, evenChar])
  · exact θ₂_ne_zero₁₁ (by simp [toR, evenChar]) (by simp [toR, evenChar])
      (by simp [toR, evenChar])

/-- **Igusa's theta form of `χ₁₀` is non-zero at `Ω`**: `−2⁻¹⁴ ∏_{m even} θ_m(Ω)² ≠ 0`. -/
theorem thetaChi10_ne_zero :
    -(1 / 2 ^ 14 : ℂ) *
      ∏ i : Fin 10, θ₂ (toR (evenChar i).1) (toR (evenChar i).2) BolzaPeriod.Ω ^ 2 ≠ 0 :=
  mul_ne_zero (by norm_num)
    (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero 2 (θ₂_evenChar_ne_zero i))

/-- **`θ₀₀(Ω)` from genus one**: `θ(2√−2) θ((4 + 2√−2)/3) + θ₂(2√−2) θ₂((4 + 2√−2)/3)`, with
Mathlib's `jacobiTheta` and `θ₂(τ) = Θ[½; 0](τ) = ∑ e^{πiτ(s + ½)²}`. -/
theorem θ₂_zero_Ω :
    θ₂ 0 0 BolzaPeriod.Ω =
      jacobiTheta (2 * BolzaPeriod.ω) * jacobiTheta ((4 + 2 * BolzaPeriod.ω) / 3) +
        Θ (1 / 2) 0 (2 * BolzaPeriod.ω) * Θ (1 / 2) 0 ((4 + 2 * BolzaPeriod.ω) / 3) := by
  have h₁ : 0 < (2 * BolzaPeriod.ω).im := by rw [← τ₁_eq]; exact im_τ₁_pos
  have h₂ : 0 < ((4 + 2 * BolzaPeriod.ω) / 3).im := by rw [← τ₂_eq]; exact im_τ₂_pos
  rw [Ω_eq, θ₂_split 0 0 α₀ β₀ im_τ₁_pos im_τ₂_pos, τ₁_eq, τ₂_eq]
  simp only [Pi.zero_apply, add_zero, sub_self, zero_div, zero_add]
  rw [Θ_eq_jacobiTheta₂ 0 0 h₁, Θ_eq_jacobiTheta₂ 0 0 h₂, jacobiTheta_eq_jacobiTheta₂,
    jacobiTheta_eq_jacobiTheta₂]
  simp

/-! ## The theta series of the lattice `ℤ` in degree two -/

/-- The lattice `ℤ ⊂ ℝ`. -/
def intLattice : Submodule ℤ ℝ := Submodule.span ℤ {1}

theorem intCast_mem_intLattice (n : ℤ) : (n : ℝ) ∈ intLattice :=
  Submodule.mem_span_singleton.2 ⟨n, by simp⟩

/-- `ℤ ≃ intLattice`, `n ↦ n`. -/
noncomputable def intLatticeEquiv : ℤ ≃ intLattice where
  toFun n := ⟨n, intCast_mem_intLattice n⟩
  invFun x := ⌊(x : ℝ)⌋
  left_inv n := Int.floor_intCast n
  right_inv x := by
    apply Subtype.ext
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 x.2
    simp only [zsmul_eq_mul, mul_one] at hc
    show ((⌊(x : ℝ)⌋ : ℤ) : ℝ) = x
    rw [← hc, Int.floor_intCast]

/-- `ℤ² ≃ intLattice²`. -/
noncomputable def pairEquiv : ℤ × ℤ ≃ (Fin 2 → intLattice) :=
  (finTwoArrowEquiv ℤ).symm.trans (Equiv.piCongrRight fun _ => intLatticeEquiv)

/-- **`θ[0; 0]` is the degree-two theta series of the lattice `ℤ`** (corpus `Siegel/Theta`). -/
theorem θ₂_zero_eq_siegelTheta (Ω : Matrix (Fin 2) (Fin 2) ℂ) :
    θ₂ 0 0 Ω = TauTrack.Siegel.siegelTheta intLattice Ω := by
  rw [θ₂, TauTrack.Siegel.siegelTheta, ← pairEquiv.tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [thTerm2, shiftPt, TauTrack.Siegel.thetaTerm, pairEquiv, intLatticeEquiv]
  congr 1
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.trace, Matrix.mul_apply,
    TauTrack.Siegel.cx, finTwoArrowEquiv]
  ring

/-- **The degree-two theta series of `ℤ` does not vanish at Bolza's point.** -/
theorem siegelTheta_intLattice_Ω_ne_zero :
    TauTrack.Siegel.siegelTheta intLattice BolzaPeriod.Ω ≠ 0 := by
  rw [← θ₂_zero_eq_siegelTheta]
  exact θ₂_ne_zero₀₀ 0 rfl rfl

end TauTrack.S73.BolzaTheta
