import TauTrack.Heegner.Level37Identities
import TauTrack.Heegner.Level11
import TauTrack.Zeros.Eisenstein
import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs

/-!
# The Heegner points of discriminants `−7` and `−4` on `X₀(37)`

On 37a1, `y² + y = x³ − x`, with the coordinates `x = g₄/φ²`, `y = h/φ⁴ − 1/2` of
`BSDLadder/X0ThirtySevenCurve.lean` (`φ = θ_C − θ_D = 2f`), and the generator `P = (0, 0)` of
`E(ℚ) ≅ ℤ`:

**Theorem (`D = −7`).** Let `τ_Q = (−17 + √−7)/74`, the root in `ℍ` of the Heegner form
`[37, 17, 2]` (`17² − 4·37·2 = −7`). Then `φ(τ_Q) ≠ 0` (`phiF_tauQ37_ne_zero`) and

  **`x(τ_Q) = 0`, `y(τ_Q) = 0`** (`XY_tauQ37`, `XY_root_formQ37`):

the Heegner point `y_K` of `K = ℚ(√−7)` is the generator `P`.

**Theorem (`D = −4`).** Let `e₂ = (−6 + i)/37`, the root of `[37, 12, 1]`. It is fixed by
`δ = (−6 −1; 37 6) ∈ Γ₀(37)`, so `φ(e₂) = 0` (`phiF_e2`) and `x`, `y` are quotients `0/0` there.
As `τ → e₂`,

  **`(x(τ), y(τ)) → (1, −1) = −2P`** (`tendsto_XY37_e2`, `tendsto_XY37_root_formE2`).

## The argument

The argument is exact: no value of a modular function is approximated.

* *Transformation laws.* `τ_Q = γτ₀` for `γ = (−1 1; 4 −5)` and `τ₀ = (1 + √−7)/2`, and
  `37τ_Q = τ₀ − 9`; the multipliers of `η²` at `γ` and at `T⁻⁹` differ by `e^{πi} = −1`
  (`etaSqExp_gammaQ`), so `t = η(z)²/η(37z)²` takes the value `t(τ_Q) = 3 − 2√−7`
  (`etaSq_tauQ37`), and `E₄(τ_Q) = (2√−7 − 3)⁴E₄(37τ_Q)` (`E₄_tauQ37`). Likewise `e₂ = γ′i` with
  `γ′ = (0 −1; 1 6)`, `37e₂ = i − 6`, and `t(e₂) = 1 − 6i` (`etaSq_e2`). Both values have norm
  `37`, so `σ = t + 37/t` is `6` at `τ_Q` and `2` at `e₂` (`sig37_tauQ37`, `sig37_e2`).
* *Identities* (`Level37Identities.lean`, by Sturm's bound): `σ = 6 − 5x − y`, and expressions
  of `E₄ ± 37²E₄(37·)` and `(θ_A − θ_B)/φ` in `x, y`.
* *Elimination at `D = −7`* (`heegner_algebra37`). The first identity gives `y = −5x`, and the
  curve leaves `x(x² − 25x + 4) = 0`. Eliminating `E₄(37τ_Q)/φ²` and `(θ_A − θ_B)/φ` from the
  other three (the step uses `1008(722 + 456s)² + 361(−2016 + 456s)² = 0` for `s² = −7`) leaves
  `Φ(x) = 1296x(x − 1)N₉(x) = 0` with `Φ` prime to `x² − 25x + 4`: so `x = 0` and `y = 0`.
* *Zeros of `φ`.* They are isolated (`eventually_phiF_ne_zero`). Where `φ ≠ 0`, the identities
  give `C(x, σ) = 0` (the curve at `y = 6 − 5x − σ`) and `2T₄ℓ(x, y) = φ²P₇(x, y)` for
  `T₄ = E₄ + 37²E₄(37·)` (`relations`), and a subresultant in `x` gives
  `s₁₁(σ, T₄, φ²)x + s₁₀(σ, T₄, φ²) = 0` (`subres`). Hence `x → −s₁₀/s₁₁` at any point where
  `s₁₁ ≠ 0`, whether or not `φ` vanishes there (`tendsto_X37`); at a zero of `φ`,
  `s₁₁ = 4T₄²(σ² − 54σ + 509)` and `s₁₀ = −4T₄²(σ − 7)(8σ − 97)`. At `τ_Q` a zero of `φ` would
  force `x → 49/221` with `C(49/221, 6) ≠ 0`; since `T₄(τ_Q) = (722 + 456√−7)E₄(τ₀) ≠ 0`
  (`E₄_tau0_ne_zero`: `√7/2` is not a height `(√3/2)/(c² − cd + d²)` of a zero of `E₄`), this
  proves `φ(τ_Q) ≠ 0`. At `e₂`, `T₄(e₂) = (2450 + 840i)E₄(i) ≠ 0` and `x → 1`, `y → 6 − 5 − 2`.

## Classical links reached

* Heegner points (Heegner 1952; Birch 1975; Gross–Zagier, Invent. Math. 84 (1986), §I.1): the
  image of `τ_Q` is the Heegner point of `K = ℚ(√−7)` (`h(−7) = 1`), and that of `e₂` is
  `u_K·P_{−4}` with `u_K = 2` in Zagier's normalization `u_K·P_D = Σ_j φ(τ_j)`. So `P_{−7} = P`
  and `P_{−4} = −P`: the coefficients `b(7)`, `b(4)` of the weight-`3/2` form of
  Gross–Kohnen–Zagier for 37a1 (Zagier's table in *Modular points, modular curves, modular
  surfaces and modular forms*, LNM 1111, 1985) are `±1` with opposite signs.
  `scripts/numerics/heegner_37a.py` (S48 stage 8(b)) has `b(4) = 1`, `b(7) = −1` numerically,
  with the other orientation of the parametrization (`b(3) = 1`).
* Since both points have infinite order, the Gross–Zagier formula gives `L′(E/K, 1) ≠ 0`, that is
  `L(E^{(−7)}, 1) ≠ 0` and `L(E^{(−4)}, 1) ≠ 0` beside `L′(E, 1) ≠ 0`: the hypotheses of
  Kolyvagin's theorem for 37a1 over these two fields.
* `φ(e₂) = 0` is the forced zero of a weight-2 form at an elliptic point of order 2.

Witness: `scripts/numerics/heegner_level37_identities.py` (the identities, the certificates, the
subresultant, the values at `τ_Q` to 40 digits, and `x`, `y` at `e₂ + εi`). Lane D, S79
(8 Dec 2026).
-/

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open Complex Filter Topology ModularGroup
open scoped MatrixGroups Manifold Real

namespace TauTrack.Heegner.Level37

open TauTrack TauTrack.BSDLadder.X0ThirtySeven
open TauTrack.Heegner.Level11 (s7 s7_sq s7_im tau0 coe_tau0 E₄_smul)

/-! ## The coordinates of 37a1 on `X₀(37)` -/

/-- `x = g₄/φ²`. -/
noncomputable def X37 (τ : ℍ) : ℂ := g4F τ / phiF τ ^ 2

/-- `y = h/φ⁴ − 1/2`. -/
noncomputable def Y37 (τ : ℍ) : ℂ := hF τ / phiF τ ^ 4 - 1 / 2

/-- `σ = t + 37/t`, `t = (η(z)/η(37z))²`, written as `(η₂ + 37η₀)/η₁`. -/
noncomputable def sig37 (τ : ℍ) : ℂ := (eta2F τ + 37 * eta0F τ) / eta1F τ

theorem etaForm_eq_etaSq (a b : ℕ) (hab : a + b = 12) (τ : ℍ) :
    etaForm a b hab τ = etaSq τ ^ a * etaSq (scaleGL 37 • τ) ^ b := by
  rw [etaForm_apply, etaSq, etaSq, coe_scaleGL_smul, Nat.cast_ofNat, pow_mul, pow_mul]

theorem eta0F_apply (τ : ℍ) : eta0F τ = etaSq (scaleGL 37 • τ) ^ 12 := by
  rw [eta0F, etaForm_eq_etaSq, pow_zero, one_mul]

theorem eta1F_apply (τ : ℍ) : eta1F τ = etaSq τ * etaSq (scaleGL 37 • τ) ^ 11 := by
  rw [eta1F, etaForm_eq_etaSq, pow_one]

theorem eta2F_apply (τ : ℍ) : eta2F τ = etaSq τ ^ 2 * etaSq (scaleGL 37 • τ) ^ 10 := by
  rw [eta2F, etaForm_eq_etaSq]

theorem etaSq_scale_ne_zero (τ : ℍ) : etaSq (scaleGL 37 • τ) ≠ 0 := fun h ↦
  etaForm_ne_zero 0 12 rfl τ (by rw [etaForm_eq_etaSq, h]; simp)

theorem etaSq_ne_zero' (τ : ℍ) : etaSq τ ≠ 0 := fun h ↦
  etaForm_ne_zero 12 0 rfl τ (by rw [etaForm_eq_etaSq, h]; simp)

/-- **`σ = t + 37/t`** with `t = (η(z)/η(37z))²`. -/
theorem sig37_eq (τ : ℍ) : sig37 τ =
    etaSq τ / etaSq (scaleGL 37 • τ) + 37 / (etaSq τ / etaSq (scaleGL 37 • τ)) := by
  have ha := etaSq_ne_zero' τ
  have hb := etaSq_scale_ne_zero τ
  rw [sig37, eta0F_apply, eta1F_apply, eta2F_apply]
  field_simp

theorem t4F_apply (τ : ℍ) : t4F τ = E₄ τ + 1369 * E₄ (scaleGL 37 • τ) := by
  simp [t4F, e4F_apply, e4bF_apply]

/-! ## The algebra at `τ_Q` -/

/-- **The elimination at `D = −7`.** Abstract values `φ ≠ 0`, `g`, `h`, `pb` of `φ`, `g₄`, `h`,
`φ_b`, `A`, `B` of `E₄(τ)`, `E₄(37τ)`, `a, b ≠ 0` of `η(τ)²`, `η(37τ)²` and `e₀, e₁, e₂` of
`η₀, η₁, η₂`, subject to the identities of `Level37Identities.lean` and to `a = (3 − 2s)b`,
`A = (2s − 3)⁴B` with `s² = −7`, force `g/φ² = 0` and `h/φ⁴ − 1/2 = 0`. -/
theorem heegner_algebra37 {s φ g h pb A B a b e0 e1 e2 : ℂ} (hs : s ^ 2 = -7) (hφ : φ ≠ 0)
    (hb : b ≠ 0) (he0 : e0 = b ^ 12) (he1 : e1 = a * b ^ 11) (he2 : e2 = a ^ 2 * b ^ 10)
    (ha : a = (3 - 2 * s) * b) (hA : A = (2 * s - 3) ^ 4 * B)
    (hr : 74 * (e0 * φ ^ 4) + e1 * (10 * (g * φ ^ 2) + 2 * h - 13 * φ ^ 4) +
      2 * (e2 * φ ^ 4) = 0)
    (hi1 : (A + 1369 * B) * (16 * (g ^ 2 * φ ^ 2) + 4 * (g * h) - 14 * (g * φ ^ 4) -
      28 * (h * φ ^ 2) - 14 * φ ^ 6) = 2500 * (g ^ 3 * φ ^ 2) + 1370 * (g ^ 2 * h) -
      1205 * (g ^ 2 * φ ^ 4) - 3560 * (g * h * φ ^ 2) - 1550 * (g * φ ^ 6) + 570 * (h * φ ^ 4) +
      285 * φ ^ 8)
    (hi2 : (A - 1369 * B) * (g ^ 2 * φ ^ 2 - φ ^ 6) + pb * φ * (342 * g ^ 3 -
      258 * (g ^ 2 * φ ^ 2) + 60 * (g * h) - 204 * (g * φ ^ 4) - 78 * (h * φ ^ 2) +
      129 * φ ^ 6) = 0)
    (hi3 : pb ^ 2 * (12 * (g * φ ^ 2) + 2 * h - 43 * φ ^ 4) =
      φ ^ 2 * (4 * (g * φ ^ 2) + 2 * h + 5 * φ ^ 4))
    (hc : 4 * h ^ 2 = φ ^ 2 * (4 * g ^ 3 - 4 * g * φ ^ 4 + φ ^ 6)) :
    g / φ ^ 2 = 0 ∧ h / φ ^ 4 - 1 / 2 = 0 := by
  obtain ⟨x, rfl⟩ : ∃ x, g = x * φ ^ 2 := ⟨g / φ ^ 2, by field_simp⟩
  obtain ⟨y, rfl⟩ : ∃ y, h = (2 * y + 1) / 2 * φ ^ 4 :=
    ⟨h / φ ^ 4 - 1 / 2, by field_simp; ring⟩
  obtain ⟨β, rfl⟩ : ∃ β, pb = β * φ := ⟨pb / φ, by field_simp⟩
  obtain ⟨e, rfl⟩ : ∃ e, B = e * φ ^ 2 := ⟨B / φ ^ 2, by field_simp⟩
  subst he0 he1 he2 ha hA
  have cancel : ∀ (k : ℕ) (P : ℂ), φ ^ k * P = 0 → P = 0 :=
    fun k P h ↦ (mul_eq_zero.mp h).resolve_left (pow_ne_zero k hφ)
  -- `t + 37/t = 6`, so `y = −5x`
  have hy : y + 5 * x = 0 := by
    have h4 : φ ^ 4 * (b ^ 12 * (y + 5 * x)) = 0 := by
      linear_combination (3 + 2 * s) / 74 * hr +
        4 * b ^ 12 * φ ^ 4 * (5 * x + y - 2 * s - 3) / 37 * hs
    exact (mul_eq_zero.mp (cancel 4 _ h4)).resolve_left (pow_ne_zero 12 hb)
  obtain rfl : y = -5 * x := by linear_combination hy
  -- the curve at `y = −5x`
  have hE : x * (x ^ 2 - 25 * x + 4) = 0 := cancel 8 _ (by linear_combination -hc / 4)
  -- `E₄ + 37²E₄(37·)`, with `E₄(τ_Q) = (2√−7 − 3)⁴E₄(37τ_Q)`
  have h1 : 2 * (722 + 456 * s) * e * (-x ^ 2 + 32 * x - 7) =
      -2175 * x ^ 3 + 8640 * x ^ 2 - 3090 * x + 285 := by
    have h8 : φ ^ 8 * (2 * (722 + 456 * s) * e * (-x ^ 2 + 32 * x - 7) -
        (-2175 * x ^ 3 + 8640 * x ^ 2 - 3090 * x + 285)) = 0 := by
      linear_combination hi1 / 2 +
        16 * e * φ ^ 8 * (x ^ 2 - 32 * x + 7) * (2 * s ^ 2 - 12 * s + 13) * hs
    linear_combination cancel 8 _ h8
  -- `E₄ − 37²E₄(37·)`
  have h2 : 2 * (-2016 + 456 * s) * e * (x ^ 2 - 1) =
      β * (-684 * x ^ 3 + 1116 * x ^ 2 - 432 * x - 180) := by
    have h8 : φ ^ 8 * (2 * (-2016 + 456 * s) * e * (x ^ 2 - 1) -
        β * (-684 * x ^ 3 + 1116 * x ^ 2 - 432 * x - 180)) = 0 := by
      linear_combination 2 * hi2 - 16 * e * φ ^ 8 * (x ^ 2 - 1) * (2 * s ^ 2 - 12 * s + 13) * hs
    linear_combination cancel 8 _ h8
  -- `(θ_A − θ_B)/φ`
  have h3 : β ^ 2 * (x - 21) = 3 - 3 * x := by
    have h6 : φ ^ 6 * (β ^ 2 * (x - 21) - (3 - 3 * x)) = 0 := by linear_combination hi3 / 2
    linear_combination cancel 6 _ h6
  -- eliminate `e` and `β`: `1008(2K)² + 361(2K')² = 0` for `K = 722 + 456s`, `K' = −2016 + 456s`
  have hΦ : 1008 * (x ^ 2 - 1) ^ 2 * (x - 21) *
      (-2175 * x ^ 3 + 8640 * x ^ 2 - 3090 * x + 285) ^ 2 +
      361 * (-x ^ 2 + 32 * x - 7) ^ 2 * (-684 * x ^ 3 + 1116 * x ^ 2 - 432 * x - 180) ^ 2 *
        (3 - 3 * x) = 0 := by
    linear_combination
      -1008 * (x ^ 2 - 1) ^ 2 * (x - 21) * (2 * (722 + 456 * s) * e * (-x ^ 2 + 32 * x - 7) +
        (-2175 * x ^ 3 + 8640 * x ^ 2 - 3090 * x + 285)) * h1 -
      361 * (-x ^ 2 + 32 * x - 7) ^ 2 * (x - 21) * (2 * (-2016 + 456 * s) * e * (x ^ 2 - 1) +
        β * (-684 * x ^ 3 + 1116 * x ^ 2 - 432 * x - 180)) * h2 -
      361 * (-x ^ 2 + 32 * x - 7) ^ 2 * (-684 * x ^ 3 + 1116 * x ^ 2 - 432 * x - 180) ^ 2 * h3 +
      1138657536 * e ^ 2 * (x - 21) * (x - 1) ^ 2 * (x + 1) ^ 2 * (x ^ 2 - 32 * x + 7) ^ 2 * hs
  -- `x = 0` by a Bézout certificate for `Φ(x, −5x)` and `x² − 25x + 4`
  have hx : x = 0 := by
    linear_combination
      ((-1720936861457 / 6754345249458585600000 : ℂ) * x +
        (32059714856311 / 5065758937093939200000 : ℂ)) * x * hΦ +
        ((38237496124713083 / 35214095603200000 : ℂ) * x ^ 10 +
        (-204656261168387726477 / 7817529223910400000 : ℂ) * x ^ 9 +
        (758727734877208272719 / 15635058447820800000 : ℂ) * x ^ 8 +
        (67969396934767401313 / 244297788247200000 : ℂ) * x ^ 7 +
        (-2672949172146724283869 / 1954382305977600000 : ℂ) * x ^ 6 +
        (4762169293583866819883 / 2605843074636800000 : ℂ) * x ^ 5 +
        (-8854453958231916799441 / 15635058447820800000 : ℂ) * x ^ 4 +
        (-53182034517760569137 / 122148894123600000 : ℂ) * x ^ 3 +
        (737307813623045118537 / 2605843074636800000 : ℂ) * x ^ 2 +
        (-885051936502201399 / 20572445326080000 : ℂ) * x + (1 / 4 : ℂ)) * hE
  subst hx
  refine ⟨by simp, ?_⟩
  field_simp
  ring

/-! ## The relations where `φ ≠ 0`, and a subresultant -/

/-- `ℓ = 4x² + xy − 3x − 7y − 7`. -/
noncomputable def ell37 (x y : ℂ) : ℂ := 4 * x ^ 2 + x * y - 3 * x - 7 * y - 7

/-- `P₇ = 1250x³ + 685x²y − 260x² − 1780xy − 1665x + 285y + 285`. -/
noncomputable def P7 (x y : ℂ) : ℂ :=
  1250 * x ^ 3 + 685 * x ^ 2 * y - 260 * x ^ 2 - 1780 * x * y - 1665 * x + 285 * y + 285

/-- The curve `y² + y = x³ − x` at `y = 6 − 5x − σ`, with the sign reversed. -/
noncomputable def cC (x σ : ℂ) : ℂ := x ^ 3 - 25 * x ^ 2 + (64 - 10 * σ) * x - σ ^ 2 + 13 * σ - 42

/-- The leading coefficient of the subresultant of `C(x, σ)` and `2Tℓ − pP₇` in `x`. -/
noncomputable def s11 (σ T p : ℂ) : ℂ :=
  -6182125 * σ ^ 3 * p ^ 2 + 4 * σ ^ 2 * T ^ 2 - 91970 * σ ^ 2 * T * p + 129193825 * σ ^ 2 * p ^ 2 -
  216 * σ * T ^ 2 + 2676950 * σ * T * p + 1050767625 * σ * p ^ 2 + 2036 * T ^ 2 + 59895600 * T * p -
  7623310725 * p ^ 2

/-- The constant coefficient of the subresultant. -/
noncomputable def s10 (σ T p : ℂ) : ℂ :=
  -469225 * σ ^ 4 * p ^ 2 - 1610 * σ ^ 3 * T * p + 29755300 * σ ^ 3 * p ^ 2 - 32 * σ ^ 2 * T ^ 2 +
  762740 * σ ^ 2 * T * p - 58746750 * σ ^ 2 * p ^ 2 + 612 * σ * T ^ 2 + 6221550 * σ * T * p -
  2172458700 * σ * p ^ 2 - 2716 * T ^ 2 - 80372880 * T * p + 9006342975 * p ^ 2

/-- **The subresultant.** On `C(x, σ) = 0` and `2Tℓ = pP₇` (with `y = 6 − 5x − σ`),
`s₁₁(σ, T, p)·x + s₁₀(σ, T, p) = 0`; at `p = 0`,
`s₁₁ = 4T²(σ² − 54σ + 509)` and `s₁₀ = −4T²(σ − 7)(8σ − 97)`. -/
theorem subres {x σ T p : ℂ} (hC : cC x σ = 0)
    (hL : 2 * T * ell37 x (6 - 5 * x - σ) = p * P7 x (6 - 5 * x - σ)) :
    s11 σ T p * x + s10 σ T p = 0 := by
  unfold cC at hC
  unfold ell37 P7 at hL
  unfold s11 s10
  linear_combination
    (1489875 * x * σ * p ^ 2 - 4350 * x * T * p + 90534375 * x * p ^ 2 + 469225 * σ ^ 2 * p ^ 2 +
      1610 * σ * T * p - 23655375 * σ * p ^ 2 + 4 * T ^ 2 - 223050 * T * p -
      257908500 * p ^ 2) * hC +
    (-685 * x * σ * p + 2 * x * T - 41625 * x * p - 2 * σ * T + 37095 * σ * p + 26 * T +
      915195 * p) * hL

/-- `R1`, the curve and `I1` in the coordinates, abstractly: with `x = g/φ²`, `y = h/φ⁴ − 1/2`,
`σ = (e₂ + 37e₀)/e₁`, **`y = 6 − 5x − σ`**, `C(x, σ) = 0` and **`2Tℓ(x, y) = φ²P₇(x, y)`**. -/
theorem relations_abstract {φ g h e0 e1 e2 T : ℂ} (hφ : φ ≠ 0) (he1 : e1 ≠ 0)
    (hr : 74 * (e0 * φ ^ 4) + e1 * (10 * (g * φ ^ 2) + 2 * h - 13 * φ ^ 4) +
      2 * (e2 * φ ^ 4) = 0)
    (hi1 : T * (16 * (g ^ 2 * φ ^ 2) + 4 * (g * h) - 14 * (g * φ ^ 4) -
      28 * (h * φ ^ 2) - 14 * φ ^ 6) = 2500 * (g ^ 3 * φ ^ 2) + 1370 * (g ^ 2 * h) -
      1205 * (g ^ 2 * φ ^ 4) - 3560 * (g * h * φ ^ 2) - 1550 * (g * φ ^ 6) + 570 * (h * φ ^ 4) +
      285 * φ ^ 8)
    (hc : 4 * h ^ 2 = φ ^ 2 * (4 * g ^ 3 - 4 * g * φ ^ 4 + φ ^ 6)) :
    h / φ ^ 4 - 1 / 2 = 6 - 5 * (g / φ ^ 2) - (e2 + 37 * e0) / e1 ∧
      cC (g / φ ^ 2) ((e2 + 37 * e0) / e1) = 0 ∧
      2 * T * ell37 (g / φ ^ 2) (h / φ ^ 4 - 1 / 2) =
        φ ^ 2 * P7 (g / φ ^ 2) (h / φ ^ 4 - 1 / 2) := by
  obtain ⟨x, rfl⟩ : ∃ x, g = x * φ ^ 2 := ⟨g / φ ^ 2, by field_simp⟩
  obtain ⟨y, rfl⟩ : ∃ y, h = (2 * y + 1) / 2 * φ ^ 4 :=
    ⟨h / φ ^ 4 - 1 / 2, by field_simp; ring⟩
  obtain ⟨σ, rfl⟩ : ∃ σ, e2 = σ * e1 - 37 * e0 := ⟨(e2 + 37 * e0) / e1, by field_simp; ring⟩
  have hx : x * φ ^ 2 / φ ^ 2 = x := by field_simp
  have hy : (2 * y + 1) / 2 * φ ^ 4 / φ ^ 4 - 1 / 2 = y := by field_simp; ring
  have hσ : (σ * e1 - 37 * e0 + 37 * e0) / e1 = σ := by field_simp; ring
  rw [hx, hy, hσ]
  have cancel : ∀ (k : ℕ) (P : ℂ), φ ^ k * P = 0 → P = 0 :=
    fun k P h ↦ (mul_eq_zero.mp h).resolve_left (pow_ne_zero k hφ)
  have hY : y = 6 - 5 * x - σ := by
    have h4 : φ ^ 4 * (e1 * (y - (6 - 5 * x - σ))) = 0 := by linear_combination hr / 2
    exact sub_eq_zero.mp ((mul_eq_zero.mp (cancel 4 _ h4)).resolve_left he1)
  subst hY
  refine ⟨rfl, cancel 8 _ (by unfold cC; linear_combination -hc / 4), ?_⟩
  have h6 : φ ^ 6 * (2 * T * ell37 x (6 - 5 * x - σ) - φ ^ 2 * P7 x (6 - 5 * x - σ)) = 0 := by
    unfold ell37 P7
    linear_combination hi1 / 2
  exact sub_eq_zero.mp (cancel 6 _ h6)

/-- **The relations on `{φ ≠ 0}`**: `y = 6 − 5x − σ` (that is, `t + 37/t = 6 − 5x − y`), the
curve, and `2(E₄ + 37²E₄(37·))ℓ(x, y) = φ²P₇(x, y)`. -/
theorem relations (τ : ℍ) (hφ : phiF τ ≠ 0) :
    Y37 τ = 6 - 5 * X37 τ - sig37 τ ∧ cC (X37 τ) (sig37 τ) = 0 ∧
      2 * t4F τ * ell37 (X37 τ) (Y37 τ) = phiF τ ^ 2 * P7 (X37 τ) (Y37 τ) :=
  relations_abstract hφ (etaForm_ne_zero 1 11 rfl τ) (r1_apply τ)
    (by rw [t4F_apply]; exact i1_apply τ) (curve_apply τ)

/-- `s₁₁` along `τ`. -/
noncomputable def S11f (τ : ℍ) : ℂ := s11 (sig37 τ) (t4F τ) (phiF τ ^ 2)

/-- `s₁₀` along `τ`. -/
noncomputable def S10f (τ : ℍ) : ℂ := s10 (sig37 τ) (t4F τ) (phiF τ ^ 2)

theorem S11f_mul_X37 (τ : ℍ) (hφ : phiF τ ≠ 0) : S11f τ * X37 τ + S10f τ = 0 := by
  obtain ⟨hY, hC, hL⟩ := relations τ hφ
  rw [hY] at hL
  exact subres hC hL

/-! ## Zeros of `φ` and limits -/

theorem phiF_ne_zero_fun : (⇑phiF : ℍ → ℂ) ≠ 0 := by
  intro h
  have h1 : qExpansion 1 phiF = 0 := by
    rw [show (⇑phiF : ℍ → ℂ) = ⇑(0 : ModularForm Γ₃₇ 2) from h]
    exact qExpansion_zero37
  have h2 := congrArg (PowerSeries.coeff 1) (map_phi2F.trans h1)
  rw [PowerSeries.coeff_map, coeff_one_phi2] at h2
  norm_num at h2

/-- **The zeros of `φ` are isolated.** -/
theorem eventually_phiF_ne_zero (τ : ℍ) : ∀ᶠ w in 𝓝[≠] τ, phiF w ≠ 0 := by
  have hf := ModularFormClass.holo phiF
  have han : AnalyticOnNhd ℂ (⇑phiF ∘ ofComplex) {z : ℂ | 0 < z.im} := fun w hw ↦
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hf hw
  rcases (han τ τ.coe_im_pos).eventually_eq_zero_or_eventually_ne_zero with h | h
  · refine absurd ?_ phiF_ne_zero_fun
    have h0 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_halfSpace_im_gt 0).isPreconnected τ.coe_im_pos h
    funext w
    simpa [ofComplex_apply] using h0 w.coe_im_pos
  · have hc : Tendsto (fun w : ℍ ↦ (w : ℂ)) (𝓝[≠] τ) (𝓝[≠] (τ : ℂ)) :=
      continuous_coe.continuousWithinAt.tendsto_nhdsWithin fun w hw h ↦ hw (UpperHalfPlane.ext h)
    filter_upwards [hc.eventually h] with w hw
    simpa [ofComplex_apply] using hw

theorem continuous_sig37 : Continuous sig37 := by
  have hc : ∀ {k : ℤ} (f : ModularForm Γ₃₇ k), Continuous ⇑f := fun f ↦
    (ModularFormClass.holo f).continuous
  exact ((hc eta2F).add (continuous_const.mul (hc eta0F))).div (hc eta1F)
    fun τ ↦ etaForm_ne_zero 1 11 rfl τ

theorem continuous_S11f : Continuous S11f := by
  have h1 := continuous_sig37
  have h2 := (ModularFormClass.holo t4F).continuous
  have h3 := (ModularFormClass.holo phiF).continuous
  unfold S11f s11
  fun_prop

theorem continuous_S10f : Continuous S10f := by
  have h1 := continuous_sig37
  have h2 := (ModularFormClass.holo t4F).continuous
  have h3 := (ModularFormClass.holo phiF).continuous
  unfold S10f s10
  fun_prop

/-- **`x` near a point where `s₁₁ ≠ 0`.** Whether or not `φ` vanishes at `τ₀`,
`x(τ) → −s₁₀/s₁₁` as `τ → τ₀`. -/
theorem tendsto_X37 {τ₀ : ℍ} (h11 : S11f τ₀ ≠ 0) :
    Tendsto X37 (𝓝[≠] τ₀) (𝓝 (-S10f τ₀ / S11f τ₀)) := by
  have hF : ContinuousAt (fun τ ↦ -S10f τ / S11f τ) τ₀ :=
    continuous_S10f.neg.continuousAt.div continuous_S11f.continuousAt h11
  have hev : (fun τ ↦ -S10f τ / S11f τ) =ᶠ[𝓝[≠] τ₀] X37 := by
    have h1 : ∀ᶠ τ in 𝓝[≠] τ₀, S11f τ ≠ 0 :=
      nhdsWithin_le_nhds (continuous_S11f.continuousAt.eventually_ne h11)
    filter_upwards [h1, eventually_phiF_ne_zero τ₀] with τ h1 h2
    rw [div_eq_iff h1]
    linear_combination -S11f_mul_X37 τ h2
  exact (hF.tendsto.mono_left nhdsWithin_le_nhds).congr' hev

theorem continuous_cC : Continuous fun v : ℂ × ℂ ↦ cC v.1 v.2 := by
  unfold cC
  fun_prop

/-- At a zero `τ₀` of `φ` with `s₁₁(τ₀) ≠ 0`, the limit `−s₁₀/s₁₁` of `x` lies on the curve. -/
theorem cC_limit {τ₀ : ℍ} (h11 : S11f τ₀ ≠ 0) : cC (-S10f τ₀ / S11f τ₀) (sig37 τ₀) = 0 := by
  have hσ : Tendsto sig37 (𝓝[≠] τ₀) (𝓝 (sig37 τ₀)) :=
    continuous_sig37.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := (continuous_cC.tendsto (-S10f τ₀ / S11f τ₀, sig37 τ₀)).comp
    ((tendsto_X37 h11).prodMk_nhds hσ)
  have hev : (fun _ ↦ (0 : ℂ)) =ᶠ[𝓝[≠] τ₀] (fun v : ℂ × ℂ ↦ cC v.1 v.2) ∘
      fun τ ↦ (X37 τ, sig37 τ) :=
    (eventually_phiF_ne_zero τ₀).mono fun τ h ↦ ((relations τ h).2.1).symm
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev)

/-! ## `D = −7`: the Heegner point `τ_Q = (−17 + √−7)/74` -/

/-- `τ_Q = (−17 + √−7)/74`, the root in `ℍ` of the Heegner form `[37, 17, 2]`. -/
noncomputable def tauQ37 : ℍ :=
  ⟨(-17 + s7) / 74, by simp [s7_im, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 7)]⟩

theorem coe_tauQ37 : (tauQ37 : ℂ) = (-17 + s7) / 74 := rfl

/-- The Heegner form `[37, 17, 2]` of level `37` and discriminant `−7`. -/
def formQ37 : TauCeti.BinaryQuadraticForm.posDef 7 :=
  ⟨⟨37, 17, 2⟩, TauCeti.BinaryQuadraticForm.mem_posDef.2 ⟨by
    simp [TauCeti.BinaryQuadraticForm.discrim_def, discrim], by norm_num⟩⟩

theorem isHeegner_formQ37 : IsHeegner 37 formQ37 := ⟨1, rfl⟩

/-- **`τ_Q` is the Heegner point of `[37, 17, 2]`.** -/
theorem root_formQ37 : TauCeti.BinaryQuadraticForm.root formQ37 = tauQ37 := by
  apply UpperHalfPlane.ext
  rw [TauCeti.BinaryQuadraticForm.coe_root, coe_tauQ37, s7]
  simp only [formQ37]
  push_cast
  ring

/-- `37τ_Q` is the root of `[1, 17, 74]`, of the same discriminant. -/
theorem lower_formQ37 : (lower formQ37 isHeegner_formQ37).val = ⟨1, 17, 74⟩ := rfl

/-- `γ = (−1 1; 4 −5)`. -/
def gammaQ : SL(2, ℤ) := ⟨!![-1, 1; 4, -5], by norm_num [Matrix.det_fin_two_of]⟩

/-- `T⁻⁹ = (1 −9; 0 1)`. -/
def tMinusNine : SL(2, ℤ) := ⟨!![1, -9; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩

theorem two_s7_sub_three_ne_zero : 2 * s7 - 3 ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp [s7_im] at this

theorem denom_gammaQ : denom gammaQ tau0 = 2 * s7 - 3 := by
  rw [ModularGroup.denom_apply, coe_tau0]
  simp [gammaQ]
  ring

theorem denom_tMinusNine : denom tMinusNine tau0 = 1 := by
  rw [ModularGroup.denom_apply]
  simp [tMinusNine]

/-- **`τ_Q = γτ₀`**, `τ₀ = (1 + √−7)/2`. -/
theorem gammaQ_smul : gammaQ • tau0 = tauQ37 := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_tauQ37]
  simp only [gammaQ, coe_tau0, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast]
  push_cast
  rw [div_eq_div_iff (by convert two_s7_sub_three_ne_zero using 1; ring) (by norm_num)]
  linear_combination -2 * s7_sq

/-- **`37τ_Q = τ₀ − 9`**. -/
theorem scale_smulQ : scaleGL 37 • tauQ37 = tMinusNine • tau0 := by
  apply UpperHalfPlane.ext
  rw [coe_scaleGL_smul, coe_specialLinearGroup_apply, coe_tauQ37]
  simp only [tMinusNine, coe_tau0, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast]
  push_cast
  ring

/-- The multipliers of `η²` at `γ` and `T⁻⁹` differ by `e^{2πi·6/12} = −1`. -/
theorem etaSqExp_gammaQ : etaSqExp gammaQ = etaSqExp tMinusNine + 6 := by
  decide

theorem stdAddChar_six : ZMod.stdAddChar (6 : ZMod 12) = -1 := by
  have h := ZMod.stdAddChar_coe (N := 12) 6
  push_cast at h
  rw [h, show 2 * (π : ℂ) * I * 6 / 12 = π * I by ring, exp_pi_mul_I]

/-- **`η(τ_Q)² = (3 − 2√−7)·η(37τ_Q)²`**: `t(τ_Q) = 3 − 2√−7`, of norm `37`. -/
theorem etaSq_tauQ37 : etaSq tauQ37 = (3 - 2 * s7) * etaSq (scaleGL 37 • tauQ37) := by
  rw [scale_smulQ, ← gammaQ_smul, etaSq_smul, etaSq_smul, etaSqExp_gammaQ,
    AddChar.map_add_eq_mul, stdAddChar_six, denom_gammaQ, denom_tMinusNine]
  ring

/-- **`E₄(τ_Q) = (2√−7 − 3)⁴E₄(37τ_Q)`**. -/
theorem E₄_tauQ37 : E₄ tauQ37 = (2 * s7 - 3) ^ 4 * E₄ (scaleGL 37 • tauQ37) := by
  rw [scale_smulQ, ← gammaQ_smul, E₄_smul, E₄_smul, denom_gammaQ, denom_tMinusNine]
  ring

/-- **`σ(τ_Q) = 6`**: `t + 37/t = (3 − 2√−7) + (3 + 2√−7)`. -/
theorem sig37_tauQ37 : sig37 tauQ37 = 6 := by
  have h1 : eta1F tauQ37 ≠ 0 := etaForm_ne_zero 1 11 rfl _
  rw [eta1F_apply, etaSq_tauQ37] at h1
  rw [sig37, eta0F_apply, eta1F_apply, eta2F_apply, etaSq_tauQ37, div_eq_iff h1]
  linear_combination 4 * etaSq (scaleGL 37 • tauQ37) ^ 12 * s7_sq

theorem tau0_im : tau0.im = Real.sqrt 7 / 2 := by
  rw [← UpperHalfPlane.coe_im, coe_tau0]
  simp [s7_im]

/-- `E₄((1 + √−7)/2) ≠ 0`: the zeros of `E₄` are the `SL₂(ℤ)`-orbit of `ρ`, at heights
`(√3/2)/(c² − cd + d²)`, and `√7/2` is not one of them. -/
theorem E₄_tau0_ne_zero : E₄ tau0 ≠ 0 := by
  intro h
  obtain ⟨c, d, -, hcd⟩ := (exists_E₄_zero_im_iff tau0.im).mp ⟨_, h, rfl⟩
  rw [tau0_im] at hcd
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set n : ℝ := (c : ℝ) ^ 2 - c * d + d ^ 2 with hn
  have hn0 : n ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hcd
    have : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have h1 : Real.sqrt 7 * n = Real.sqrt 3 := by
    field_simp at hcd
    linarith
  have h2 : 7 * n ^ 2 = 3 := by
    have := congrArg (· ^ 2) h1
    simp only [mul_pow, h7, h3] at this
    linarith
  have h4 : (7 : ℤ) * (c ^ 2 - c * d + d ^ 2) ^ 2 = 3 := by
    rw [hn] at h2
    exact_mod_cast h2
  generalize (c ^ 2 - c * d + d ^ 2) ^ 2 = k at h4
  omega

/-- `T₄(τ_Q) = E₄(τ_Q) + 37²E₄(37τ_Q) = (722 + 456√−7)E₄(τ₀) ≠ 0`. -/
theorem t4F_tauQ37_ne_zero : t4F tauQ37 ≠ 0 := by
  have h : t4F tauQ37 = (722 + 456 * s7) * E₄ tau0 := by
    rw [t4F_apply, E₄_tauQ37, scale_smulQ, E₄_smul, denom_tMinusNine]
    linear_combination (16 * s7 ^ 2 - 96 * s7 + 104) * E₄ tau0 * s7_sq
  rw [h]
  refine mul_ne_zero ?_ E₄_tau0_ne_zero
  intro h0
  have := congrArg Complex.im h0
  simp [s7_im] at this

/-- **`φ(τ_Q) ≠ 0`.** Were `φ(τ_Q) = 0`, then `s₁₁(τ_Q) = 884T₄(τ_Q)² ≠ 0` and `x` would tend
to `−s₁₀/s₁₁ = 49/221` at `τ_Q`, a point with `C(49/221, 6) ≠ 0`. -/
theorem phiF_tauQ37_ne_zero : phiF tauQ37 ≠ 0 := by
  intro h0
  have hT := t4F_tauQ37_ne_zero
  have h11 : S11f tauQ37 = 884 * t4F tauQ37 ^ 2 := by
    rw [S11f, sig37_tauQ37, h0]
    unfold s11
    ring
  have h10 : S10f tauQ37 = -196 * t4F tauQ37 ^ 2 := by
    rw [S10f, sig37_tauQ37, h0]
    unfold s10
    ring
  have hne : S11f tauQ37 ≠ 0 := by
    rw [h11]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hT)
  have h := cC_limit hne
  rw [h10, h11, sig37_tauQ37,
    show -(-196 * t4F tauQ37 ^ 2) / (884 * t4F tauQ37 ^ 2) = 49 / 221 by field_simp; ring] at h
  norm_num [cC] at h

/-- **H1 at level `37`, `D = −7`.** The Heegner point `τ_Q` of `[37, 17, 2]` goes to
**`P = (0, 0)`** on 37a1: `x(τ_Q) = 0`, `y(τ_Q) = 0`. -/
theorem XY_tauQ37 : X37 tauQ37 = 0 ∧ Y37 tauQ37 = 0 :=
  heegner_algebra37 s7_sq phiF_tauQ37_ne_zero (etaSq_scale_ne_zero tauQ37)
    (eta0F_apply tauQ37) (eta1F_apply tauQ37) (eta2F_apply tauQ37) etaSq_tauQ37 E₄_tauQ37
    (r1_apply tauQ37) (i1_apply tauQ37) (i2_apply tauQ37) (i3_apply tauQ37)
    (curve_apply tauQ37)

theorem XY_root_formQ37 : X37 (TauCeti.BinaryQuadraticForm.root formQ37) = 0 ∧
    Y37 (TauCeti.BinaryQuadraticForm.root formQ37) = 0 := by
  rw [root_formQ37]
  exact XY_tauQ37

/-! ## `D = −4`: the elliptic point `e₂ = (−6 + i)/37` -/

/-- `e₂ = (−6 + i)/37`, the root in `ℍ` of the Heegner form `[37, 12, 1]`. -/
noncomputable def e2 : ℍ := ⟨(-6 + I) / 37, by simp⟩

theorem coe_e2 : (e2 : ℂ) = (-6 + I) / 37 := rfl

/-- The Heegner form `[37, 12, 1]` of level `37` and discriminant `−4`. -/
def formE2 : TauCeti.BinaryQuadraticForm.posDef 4 :=
  ⟨⟨37, 12, 1⟩, TauCeti.BinaryQuadraticForm.mem_posDef.2 ⟨by
    simp [TauCeti.BinaryQuadraticForm.discrim_def, discrim], by norm_num⟩⟩

theorem isHeegner_formE2 : IsHeegner 37 formE2 := ⟨1, rfl⟩

/-- **`e₂` is the Heegner point of `[37, 12, 1]`.** -/
theorem root_formE2 : TauCeti.BinaryQuadraticForm.root formE2 = e2 := by
  apply UpperHalfPlane.ext
  have h4 : √((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [TauCeti.BinaryQuadraticForm.coe_root, coe_e2, h4]
  simp only [formE2]
  push_cast
  ring

/-- `37e₂` is the root of `[1, 12, 37]`. -/
theorem lower_formE2 : (lower formE2 isHeegner_formE2).val = ⟨1, 12, 37⟩ := rfl

/-- `γ = (0 −1; 1 6)`. -/
def gammaE : SL(2, ℤ) := ⟨!![0, -1; 1, 6], by norm_num [Matrix.det_fin_two_of]⟩

/-- `T⁻⁶ = (1 −6; 0 1)`. -/
def tMinusSix : SL(2, ℤ) := ⟨!![1, -6; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩

/-- `δ = (−6 −1; 37 6) ∈ Γ₀(37)`, of order `4`, fixing `e₂`. -/
def delta : SL(2, ℤ) := ⟨!![-6, -1; 37, 6], by norm_num [Matrix.det_fin_two_of]⟩

theorem delta_mem : delta ∈ Gamma0 37 := by
  rw [Gamma0_mem]
  decide

theorem denom_gammaE : denom gammaE UpperHalfPlane.I = I + 6 := by
  rw [ModularGroup.denom_apply, UpperHalfPlane.coe_I]
  simp [gammaE]

theorem denom_tMinusSix : denom tMinusSix UpperHalfPlane.I = 1 := by
  rw [ModularGroup.denom_apply]
  simp [tMinusSix]

theorem denom_delta : denom delta e2 = I := by
  rw [ModularGroup.denom_apply, coe_e2]
  simp [delta]
  ring

/-- **`e₂ = γi`**. -/
theorem gammaE_smul : gammaE • UpperHalfPlane.I = e2 := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_e2, UpperHalfPlane.coe_I]
  simp only [gammaE, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast]
  push_cast
  have h : (1 : ℂ) * I + 6 ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
  rw [div_eq_div_iff h (by norm_num)]
  linear_combination -I_sq

/-- **`37e₂ = i − 6`**. -/
theorem scale_smulE : scaleGL 37 • e2 = tMinusSix • UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  rw [coe_scaleGL_smul, coe_specialLinearGroup_apply, coe_e2, UpperHalfPlane.coe_I]
  simp only [tMinusSix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast]
  push_cast
  ring

/-- **`δe₂ = e₂`**: `e₂` is an elliptic point of order `2` of `Γ₀(37)`. -/
theorem delta_smul : delta • e2 = e2 := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_e2]
  simp only [delta, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast]
  push_cast
  rw [show (37 : ℂ) * ((-6 + I) / 37) + 6 = I by ring, div_eq_div_iff I_ne_zero (by norm_num)]
  linear_combination -I_sq

/-- **`φ(e₂) = 0`**: a form of weight `2` vanishes at an elliptic point of order `2`. -/
theorem phiF_e2 : phiF e2 = 0 := by
  have h := SlashInvariantForm.slash_action_eqn_SL'' phiF delta_mem e2
  rw [delta_smul, denom_delta, zpow_two, I_mul_I] at h
  linear_combination h / 2

theorem etaSqExp_gammaE : etaSqExp gammaE = etaSqExp tMinusSix + 9 := by
  decide

theorem stdAddChar_nine : ZMod.stdAddChar (9 : ZMod 12) = -I := by
  have h := ZMod.stdAddChar_coe (N := 12) 9
  push_cast at h
  rw [h, show 2 * (π : ℂ) * I * 9 / 12 = π * I + π / 2 * I by ring, exp_add, exp_pi_mul_I,
    exp_pi_div_two_mul_I]
  ring

/-- **`η(e₂)² = (1 − 6i)·η(37e₂)²`**: `t(e₂) = 1 − 6i`, of norm `37`. -/
theorem etaSq_e2 : etaSq e2 = (1 - 6 * I) * etaSq (scaleGL 37 • e2) := by
  rw [scale_smulE, ← gammaE_smul, etaSq_smul, etaSq_smul, etaSqExp_gammaE,
    AddChar.map_add_eq_mul, stdAddChar_nine, denom_gammaE, denom_tMinusSix]
  linear_combination
    -(ZMod.stdAddChar (etaSqExp tMinusSix) * etaSq UpperHalfPlane.I) * I_sq

/-- **`σ(e₂) = 2`**: `t + 37/t = (1 − 6i) + (1 + 6i)`. -/
theorem sig37_e2 : sig37 e2 = 2 := by
  have h1 : eta1F e2 ≠ 0 := etaForm_ne_zero 1 11 rfl _
  rw [eta1F_apply, etaSq_e2] at h1
  rw [sig37, eta0F_apply, eta1F_apply, eta2F_apply, etaSq_e2, div_eq_iff h1]
  linear_combination 36 * etaSq (scaleGL 37 • e2) ^ 12 * I_sq

/-- `T₄(e₂) = ((6 + i)⁴ + 37²)E₄(i) = (2450 + 840i)E₄(i) ≠ 0`. -/
theorem t4F_e2_ne_zero : t4F e2 ≠ 0 := by
  have h : t4F e2 = (2450 + 840 * I) * E₄ UpperHalfPlane.I := by
    rw [t4F_apply, scale_smulE, ← gammaE_smul, E₄_smul, E₄_smul, denom_gammaE,
      denom_tMinusSix]
    linear_combination (I ^ 2 + 24 * I + 215) * E₄ UpperHalfPlane.I * I_sq
  rw [h]
  refine mul_ne_zero ?_ E₄_I_ne_zero
  intro h0
  have := congrArg Complex.re h0
  simp at this

theorem S11f_e2 : S11f e2 = 1620 * t4F e2 ^ 2 := by
  rw [S11f, sig37_e2, phiF_e2]
  unfold s11
  ring

theorem S10f_e2 : S10f e2 = -1620 * t4F e2 ^ 2 := by
  rw [S10f, sig37_e2, phiF_e2]
  unfold s10
  ring

/-- **H1 at level `37`, `D = −4`, for `x`.** `x(τ) → 1` as `τ → e₂`. -/
theorem tendsto_X37_e2 : Tendsto X37 (𝓝[≠] e2) (𝓝 1) := by
  have hne : S11f e2 ≠ 0 := by
    rw [S11f_e2]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 t4F_e2_ne_zero)
  have ht := t4F_e2_ne_zero
  have h := tendsto_X37 hne
  rwa [S10f_e2, S11f_e2, show -(-1620 * t4F e2 ^ 2) / (1620 * t4F e2 ^ 2) = 1 by field_simp] at h

/-- **H1 at level `37`, `D = −4`.** As `τ → e₂`, `(x(τ), y(τ)) → (1, −1) = −2P` on 37a1. -/
theorem tendsto_XY37_e2 :
    Tendsto X37 (𝓝[≠] e2) (𝓝 1) ∧ Tendsto Y37 (𝓝[≠] e2) (𝓝 (-1)) := by
  refine ⟨tendsto_X37_e2, ?_⟩
  have hσ : Tendsto sig37 (𝓝[≠] e2) (𝓝 2) := by
    have := (continuous_sig37.continuousAt (x := e2)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {e2}ᶜ))
    rwa [sig37_e2] at this
  have hev : (fun τ ↦ 6 - 5 * X37 τ - sig37 τ) =ᶠ[𝓝[≠] e2] Y37 :=
    (eventually_phiF_ne_zero e2).mono fun τ h ↦ ((relations τ h).1).symm
  have h := ((tendsto_const_nhds (x := (6 : ℂ))).sub (tendsto_X37_e2.const_mul 5)).sub hσ
  rw [show (6 : ℂ) - 5 * 1 - 2 = -1 by norm_num] at h
  exact h.congr' hev

theorem tendsto_XY37_root_formE2 :
    Tendsto X37 (𝓝[≠] (TauCeti.BinaryQuadraticForm.root formE2)) (𝓝 1) ∧
      Tendsto Y37 (𝓝[≠] (TauCeti.BinaryQuadraticForm.root formE2)) (𝓝 (-1)) := by
  rw [root_formE2]
  exact tendsto_XY37_e2

end TauTrack.Heegner.Level37
