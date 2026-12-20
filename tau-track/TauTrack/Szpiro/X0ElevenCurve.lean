module

public import TauTrack.S73.ElevenFourFricke
public import TauTrack.SerreDerivative.QExpansion
public import Mathlib.NumberTheory.ModularForms.Derivative

/-!
# `X₀(11)` is the curve `y² + y = x³ − x² − 10x − 20`: Fricke's functions

Let `g = η(z)²η(11z)² = q − 2q² − q³ + ⋯` (`eta11Form`), `E₂* = E₂(z) − 11E₂(11z)` and
`E₄ = E₄(z)`, all on `Γ₀(11)`. Put

  `F₄ = −E₄/120 − (299/125)g² + (121/250)gE₂* + (121/12000)E₂*² = 1 − 2q − 2q² + q³ + ⋯`,

a modular form of weight `4`, and `G₈ = g·ϑ₄F₄ − 2F₄·ϑ₂g = g·DF₄ − 2F₄·Dg = −2q + 10q² − ⋯`
(`ϑ_k = D − (k/12)E₂` the Serre derivative, `D = q d/dq`; the `E₂` terms cancel), a modular form
of weight `8`. The modular functions

  `X = F₄/g² = q⁻² + 2q⁻¹ + 4 + 5q + 8q² + ⋯`,   `2Y + 1 = G₈/g⁴ = DX/g`

satisfy **`Y² + Y = X³ − X² − 10X − 20`** (`curve_identity`): the weight-16 identity
`G₈² = g²(4F₄³ − 4F₄²g² − 40F₄g⁴ − 79g⁶)` holds by Sturm's bound (`q⁰, …, q¹⁶`). With
`P = X − 1/3`, `Q = 2Y + 1` this is `Q² = 4P³ − (124/3)P − 2501/27`, the Weierstrass form with
`c₄ = 496 = 12·124/3` and `c₆ = 20008 = 216·2501/27` of 11a1. By construction `DX = g·(2Y + 1)`,
that is, **`dX/(2Y + 1) = 2πi f(z) dz`**: the invariant differential of 11a1 pulls back to
`2πi f(z) dz`, Manin constant `1`.

At the cusp `0` the Fricke involution `W = (0 −1; 11 0)` gives `X(−1/(11z)) = F₄ᵂ/g²` with
`F₄ᵂ = −(121/120)E₄(11z) − (299/125)g² + (121/250)gE₂* + (121/12000)E₂*² = 16q² + 57q³ + ⋯`
(`X_fricke`), and `F₄ᵂ − 16g² = 121q³ + ⋯`, so **`X → 16` at the cusp `0`** (`tendsto_X_fricke`):
the cusp `0` lies over `x = 16`, the abscissa of the rational `5`-torsion points `(16, 60)` and
`(16, −61)` of 11a1 (Ogg's cuspidal subgroup of `J₀(11)`, of order `5`).

## Main results

* `curve_identity`, `curve_PQ`: the equation of 11a1 in `X, Y` and in Weierstrass form `P, Q`.
* `D_P`: `DP = g·Q`, the pull-back of the invariant differential.
* `P_smul`, `Q_smul`: invariance under `Γ₀(11)`; `tendsto_norm_P`: the pole at `∞`.
* `isBoundedAtImInfty_X_fricke`, `tendsto_X_fricke`: the value `16` at the cusp `0`.

This is the classical parametrization of `X₀(11)` by Fricke and Klein (R. Fricke, *Die
elliptischen Funktionen und ihre Anwendungen* II, 1922; see also Ligozat, *Courbes modulaires de
genre 1*, Bull. SMF Mém. 43 (1975)), written with Eisenstein series and `η` instead of
`℘`-functions. Numerical witness: `scripts/numerics/szpiro_x0_11_parametrization.py`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti.EisensteinSeries TauCeti TauCeti.ModularForm
open CongruenceSubgroup Matrix.SpecialLinearGroup ModularGroup Complex Filter Topology
open scoped MatrixGroups Real ArithmeticFunction.sigma Manifold

namespace TauTrack.Szpiro.X0Eleven

open TauTrack TauTrack.ElevenFive TauTrack.S73.ElevenFour PowerSeries

/-! ## Coefficients of `g` up to `q¹⁶` -/

theorem pent_eleven : (pentagonalSeries ℤ).coeff 11 = 0 :=
  RankinSelberg.pentagonal_coeff_zero_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem pent_twelve : (pentagonalSeries ℤ).coeff 12 = -1 := by
  rw [RankinSelberg.pentagonalSeries_coeff_val 3 (by simp [pentagonal_def]),
    Int.negOnePow_odd 3 (by decide)]
  rfl

/-- `a₁₃ = 4`. -/
theorem newform11_thirteen : newform11 13 = 4 := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := pent_vals
  have p11 := pent_eleven
  have p12 := pent_twelve
  rw [newform11, eta11Series]
  nth_rw 1 [show (13 : ℕ) = 12 + 1 from rfl]
  rw [PowerSeries.coeff_succ_X_mul, ← map_mul]
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, PowerSeries.coeff_expand,
    p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12]

/-- The coefficients `a₀, …, a₁₆` of `g`. -/
def gT (n : ℕ) : ℤ := [0, 1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, -2, 4, 4, -1, -4].getD n 0

theorem newform11_eq_gT {n : ℕ} (hn : n ≤ 16) : newform11 n = gT n := by
  obtain ⟨n3, n4, n5, n6, n7, n8, n9, n10⟩ := newform11_vals
  have n0 := newform11_zero
  have n1 := newform11_one
  have n2 := newform11_two
  have n11 : newform11 11 = 1 := RankinSelberg.newform11_eleven
  have n13 := newform11_thirteen
  have n12 : newform11 12 = -2 := by
    rw [show (12 : ℕ) = 3 * 4 from rfl, newform11_mul_coprime (by decide), n3, n4]; rfl
  have n14 : newform11 14 = 4 := by
    rw [show (14 : ℕ) = 2 * 7 from rfl, newform11_mul_coprime (by decide), n2, n7]; rfl
  have n15 : newform11 15 = -1 := by
    rw [show (15 : ℕ) = 3 * 5 from rfl, newform11_mul_coprime (by decide), n3, n5]; rfl
  have n16 : newform11 16 = -4 := by
    have h := newform11_prime_pow Nat.prime_two (by norm_num) 2
    have h4 : newform11 (2 ^ 2) = 2 := n4
    have h8 : newform11 (2 ^ 3) = 0 := n8
    norm_num at h h4 h8
    rw [h, n2, n8, n4]
    rfl
  interval_cases n <;> simp [gT, *]

/-! ## Truncated Cauchy products -/

/-- The Cauchy product of two coefficient sequences. -/
def cv (a b : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ Finset.range (n + 1), a i * b (n - i)

/-- `θ = q d/dq` on coefficient sequences. -/
def th (a : ℕ → ℤ) (n : ℕ) : ℤ := n * a n

theorem coeff_mul_cv {A B : ℂ⟦X⟧} {a b : ℕ → ℤ} {N : ℕ}
    (hA : ∀ n ≤ N, A.coeff n = a n) (hB : ∀ n ≤ N, B.coeff n = b n) :
    ∀ n ≤ N, (A * B).coeff n = (cv a b n : ℂ) := by
  intro n hn
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, cv]
  push_cast
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hA i (hi'.trans hn), hB (n - i) ((Nat.sub_le n i).trans hn)]

theorem coeff_theta_th {A : ℂ⟦X⟧} {a : ℕ → ℤ} {N : ℕ} (hA : ∀ n ≤ N, A.coeff n = a n) :
    ∀ n ≤ N, (theta A).coeff n = (th a n : ℂ) := by
  intro n hn
  rw [coeff_theta, hA n hn, th]
  push_cast
  ring

/-! ## The forms `F₄` and `G₈` -/

theorem Γ₁₁_le : Γ₁₁ ≤ 𝒮ℒ := Subgroup.map_le_range _ _

/-- `F₄ = −E₄/120 − (299/125)g² + (121/250)gE₂* + (121/12000)E₂*² = X·g²`. -/
noncomputable def F4 : ModularForm Γ₁₁ 4 :=
  (-1 / 120 : ℂ) • e4 + (-299 / 125 : ℂ) • gg + (121 / 250 : ℂ) • ge + (121 / 12000 : ℂ) • ee

/-- `G₈ = g·ϑ₄F₄ − 2F₄·ϑ₂g`, the Rankin–Cohen bracket `−[F₄, g]/2`. -/
noncomputable def G8 : ModularForm Γ₁₁ 8 :=
  ModularForm.mcast (by norm_num) (gF.mul (Derivative.serreDerivativeMF 4 F4 Γ₁₁_le)) -
    (2 : ℂ) • ModularForm.mcast (by norm_num) (F4.mul (Derivative.serreDerivativeMF 2 gF Γ₁₁_le))

/-- The coefficients of `E₄`. -/
def e4T (n : ℕ) : ℤ := if n = 0 then 1 else 240 * (σ 3 n : ℤ)

/-- The coefficients `q⁰, …, q¹⁶` of `F₄`. -/
def F4T (n : ℕ) : ℤ :=
  [1, -2, -2, 1, 7, -3, 21, -26, 1, -55, -67, 240, 8, -118, -46, 133, -73].getD n 0

/-- The coefficients of `G₈ = g·DF₄ − 2F₄·Dg`. -/
def G8T (n : ℕ) : ℤ := cv gT (th F4T) n - 2 * cv F4T (th gT) n

theorem coeff_gF_le : ∀ n ≤ 16, (qExpansion 1 gF).coeff n = (gT n : ℂ) := fun n hn ↦ by
  rw [coeff_gF, newform11_eq_gT hn]

theorem coeff_eF_le : ∀ n ≤ 16, (qExpansion 1 eF).coeff n = (eI n : ℂ) := fun n _ ↦ coeff_eF n

theorem coeff_e4_le : ∀ n ≤ 16, (qExpansion 1 e4).coeff n = (e4T n : ℂ) := fun n _ ↦ by
  rw [coeff_e4, e4T]
  split_ifs <;> push_cast <;> rfl

theorem qExpansion_mul11 {a b : ℤ} (f : ModularForm Γ₁₁ a) (g : ModularForm Γ₁₁ b) :
    qExpansion 1 (f.mul g) = qExpansion 1 f * qExpansion 1 g :=
  ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_Γ₁₁ f g

theorem coeff_mul_le {a b : ℤ} {f : ModularForm Γ₁₁ a} {g : ModularForm Γ₁₁ b} {u v : ℕ → ℤ}
    (hf : ∀ n ≤ 16, (qExpansion 1 f).coeff n = (u n : ℂ))
    (hg : ∀ n ≤ 16, (qExpansion 1 g).coeff n = (v n : ℂ)) :
    ∀ n ≤ 16, (qExpansion 1 (f.mul g)).coeff n = (cv u v n : ℂ) := by
  rw [qExpansion_mul11]
  exact coeff_mul_cv hf hg

theorem F4T_spec : ∀ n ≤ 16, -100 * e4T n - 28704 * cv gT gT n + 5808 * cv gT eI n +
    121 * cv eI eI n = 12000 * F4T n := by
  decide

theorem coeff_F4_le : ∀ n ≤ 16, (qExpansion 1 F4).coeff n = (F4T n : ℂ) := by
  intro n hn
  have h1 := coeff_mul_le coeff_gF_le coeff_gF_le n hn
  have h2 := coeff_mul_le coeff_gF_le coeff_eF_le n hn
  have h3 := coeff_mul_le coeff_eF_le coeff_eF_le n hn
  have h4 := coeff_e4_le n hn
  have hZ : ((-100 * e4T n - 28704 * cv gT gT n + 5808 * cv gT eI n + 121 * cv eI eI n : ℤ) : ℂ) =
      ((12000 * F4T n : ℤ) : ℂ) := congrArg _ (F4T_spec n hn)
  push_cast at hZ
  rw [← c4_apply, F4]
  simp only [map_add, map_smul, smul_eq_mul, c4_apply, h4]
  change _ + _ * (qExpansion 1 (gF.mul gF)).coeff n + _ * (qExpansion 1 (gF.mul eF)).coeff n +
    _ * (qExpansion 1 (eF.mul eF)).coeff n = _
  rw [h1, h2, h3]
  linear_combination hZ / 12000

open Derivative in
theorem G8_apply (τ : ℍ) : G8 τ = gF τ * D F4 τ - 2 * (F4 τ * D gF τ) := by
  simp only [G8, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
  change gF τ * serreDerivative 4 F4 τ - 2 * (F4 τ * serreDerivative 2 gF τ) = _
  simp only [serreDerivative_apply]
  ring

open Derivative in
theorem coe_G8 : ⇑G8 = ⇑gF * D ⇑F4 - (2 : ℂ) • (⇑F4 * D ⇑gF) := by
  funext τ
  simp [G8_apply]

theorem isQNice11 {k : ℤ} (f : ModularForm Γ₁₁ k) : IsQNice ⇑f where
  per := SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_Γ₁₁
  hol := f.holo'
  bdd := ModularFormClass.bdd_at_infty f

theorem qExpansion_G8 : qExpansion 1 G8 = qExpansion 1 gF * theta (qExpansion 1 F4) -
    (2 : ℂ) • (qExpansion 1 F4 * theta (qExpansion 1 gF)) := by
  have hg := isQNice11 gF
  have hF := isQNice11 F4
  rw [coe_G8, UpperHalfPlane.qExpansion_sub (hg.mul hF.deriv).analyticAt
    ((hF.mul hg.deriv).smul 2).analyticAt, UpperHalfPlane.qExpansion_smul
    (hF.mul hg.deriv).analyticAt, UpperHalfPlane.qExpansion_mul hg.analyticAt hF.deriv.analyticAt,
    UpperHalfPlane.qExpansion_mul hF.analyticAt hg.deriv.analyticAt, qExpansion_D hF,
    qExpansion_D hg]

theorem coeff_G8_le : ∀ n ≤ 16, (qExpansion 1 G8).coeff n = (G8T n : ℂ) := by
  intro n hn
  rw [qExpansion_G8, map_sub, PowerSeries.coeff_smul,
    coeff_mul_cv coeff_gF_le (coeff_theta_th coeff_F4_le) n hn,
    coeff_mul_cv coeff_F4_le (coeff_theta_th coeff_gF_le) n hn, G8T, smul_eq_mul]
  push_cast
  ring

/-! ## The weight-16 identity -/

/-- The coefficient functional `F ↦ a_n(F)` on `M₁₆(Γ₀(11))`. -/
noncomputable def c16 (n : ℕ) : ModularForm Γ₁₁ 16 →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff n).comp (qExpansionAt 1)

theorem c16_apply (n : ℕ) (f : ModularForm Γ₁₁ 16) : c16 n f = (qExpansion 1 f).coeff n := by
  rw [c16, LinearMap.comp_apply, qExpansionAt_one, CongruenceSubgroup.strictWidthInfty_Gamma0]

/-- `g²F₄³`. -/
noncomputable def m1 : ModularForm Γ₁₁ 16 := ModularForm.mcast (by norm_num)
  (gg.mul (F4.mul (F4.mul F4)))

/-- `g⁴F₄²`. -/
noncomputable def m2 : ModularForm Γ₁₁ 16 := ModularForm.mcast (by norm_num)
  ((gg.mul gg).mul (F4.mul F4))

/-- `g⁶F₄`. -/
noncomputable def m3 : ModularForm Γ₁₁ 16 := ModularForm.mcast (by norm_num)
  ((gg.mul (gg.mul gg)).mul F4)

/-- `g⁸`. -/
noncomputable def m4 : ModularForm Γ₁₁ 16 := ModularForm.mcast (by norm_num)
  ((gg.mul gg).mul (gg.mul gg))

/-- `G₈²`. -/
noncomputable def m0 : ModularForm Γ₁₁ 16 := G8.mul G8

/-- The coefficients of `g²`. -/
def g2T : ℕ → ℤ := cv gT gT

/-- The integer identity behind `sturm16`. -/
theorem table16 : ∀ n ≤ 16, cv G8T G8T n = 4 * cv g2T (cv F4T (cv F4T F4T)) n -
    4 * cv (cv g2T g2T) (cv F4T F4T) n - 40 * cv (cv g2T (cv g2T g2T)) F4T n -
    79 * cv (cv g2T g2T) (cv g2T g2T) n := by
  decide

theorem coeff_gg_le : ∀ n ≤ 16, (qExpansion 1 gg).coeff n = (g2T n : ℂ) :=
  coeff_mul_le coeff_gF_le coeff_gF_le

/-- **The weight-16 identity** `G₈² = 4g²F₄³ − 4g⁴F₄² − 40g⁶F₄ − 79g⁸`, by Sturm's bound for
`M₁₆(Γ₀(11))` (coefficients `q⁰, …, q¹⁶`). -/
theorem sturm16 : m0 = (4 : ℂ) • m1 - (4 : ℂ) • m2 - (40 : ℂ) • m3 - (79 : ℂ) • m4 := by
  have hw : Γ₁₁.strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 11
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ₁₁] at hi
  have hi16 : i ≤ 16 := by simpa using hi
  rw [hw, ← c16_apply, ← c16_apply]
  simp only [map_sub, map_smul, smul_eq_mul, c16_apply]
  simp only [m0, m1, m2, m3, m4, ModularForm.qExpansion_mcast]
  rw [coeff_mul_le coeff_G8_le coeff_G8_le i hi16,
    coeff_mul_le coeff_gg_le (coeff_mul_le coeff_F4_le (coeff_mul_le coeff_F4_le coeff_F4_le))
      i hi16,
    coeff_mul_le (coeff_mul_le coeff_gg_le coeff_gg_le) (coeff_mul_le coeff_F4_le coeff_F4_le)
      i hi16,
    coeff_mul_le (coeff_mul_le coeff_gg_le (coeff_mul_le coeff_gg_le coeff_gg_le)) coeff_F4_le
      i hi16,
    coeff_mul_le (coeff_mul_le coeff_gg_le coeff_gg_le) (coeff_mul_le coeff_gg_le coeff_gg_le)
      i hi16]
  exact_mod_cast table16 i hi16

theorem sturm16_apply (τ : ℍ) : G8 τ ^ 2 = gF τ ^ 2 * (4 * F4 τ ^ 3 - 4 * F4 τ ^ 2 * gF τ ^ 2 -
    40 * F4 τ * gF τ ^ 4 - 79 * gF τ ^ 6) := by
  have h := congrArg (fun f : ModularForm Γ₁₁ 16 ↦ f τ) sturm16
  have hgg : ∀ τ, gg τ = gF τ * gF τ := fun _ ↦ rfl
  have hG : (G8.mul G8) τ = G8 τ * G8 τ := rfl
  simp only [m0, m1, m2, m3, m4, _root_.sub_apply, _root_.smul_apply, ModularForm.coe_mcast,
    ModularForm.coe_mul, Pi.mul_apply, smul_eq_mul, hgg, hG] at h
  linear_combination h

/-! ## The modular functions `X` and `Y` -/

theorem gF_ne_zero (τ : ℍ) : gF τ ≠ 0 := eta11Form_ne_zero' τ

/-- `X = F₄/g² = q⁻² + 2q⁻¹ + 4 + 5q + ⋯`. -/
noncomputable def X (τ : ℍ) : ℂ := F4 τ / gF τ ^ 2

/-- `2Y + 1 = G₈/g⁴`, so `Y = −q⁻³ − 3q⁻² − 7q⁻¹ − 13 − ⋯`. -/
noncomputable def Y (τ : ℍ) : ℂ := (G8 τ / gF τ ^ 4 - 1) / 2

/-- `P = X − 1/3`, the Weierstrass coordinate `℘`. -/
noncomputable def P (τ : ℍ) : ℂ := F4 τ / gF τ ^ 2 - 1 / 3

/-- `Q = 2Y + 1`, the Weierstrass coordinate `℘'`. -/
noncomputable def Q (τ : ℍ) : ℂ := G8 τ / gF τ ^ 4

/-- **`X₀(11)` is 11a1**: `Y² + Y = X³ − X² − 10X − 20` on `ℍ`. -/
theorem curve_identity (τ : ℍ) : Y τ ^ 2 + Y τ = X τ ^ 3 - X τ ^ 2 - 10 * X τ - 20 := by
  have h := sturm16_apply τ
  have hg := gF_ne_zero τ
  simp only [X, Y]
  field_simp
  linear_combination h

/-- The Weierstrass form: **`Q² = 4P³ − (124/3)P − 2501/27`**. -/
theorem curve_PQ (τ : ℍ) : Q τ ^ 2 = 4 * P τ ^ 3 - 124 / 3 * P τ - 2501 / 27 := by
  have h := sturm16_apply τ
  have hg := gF_ne_zero τ
  simp only [P, Q]
  field_simp
  linear_combination 729 * h

/-! ## The differential `dX/(2Y + 1)` -/

open Derivative in
/-- `D(F/G² − c) = (G·DF − 2F·DG)/G³`. -/
theorem D_div_sq_sub {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G) (c : ℂ) (τ : ℍ)
    (hGτ : G τ ≠ 0) :
    D (fun τ ↦ F τ / G τ ^ 2 - c) τ = (G τ * D F τ - 2 * F τ * D G τ) / G τ ^ 3 := by
  have hF' := (UpperHalfPlane.mdifferentiableAt_iff.mp (hF τ)).hasDerivAt
  have hG' := (UpperHalfPlane.mdifferentiableAt_iff.mp (hG τ)).hasDerivAt
  have hc : ∀ H : ℍ → ℂ, (H ∘ ofComplex) (τ : ℂ) = H τ := fun H ↦ by
    simp [Function.comp_apply, ofComplex_apply]
  have hG0 : (G ∘ ofComplex) (τ : ℂ) ≠ 0 := by rw [hc]; exact hGτ
  have h := (hF'.div (hG'.pow 2) (pow_ne_zero 2 hG0)).sub_const c
  have e : (fun τ ↦ F τ / G τ ^ 2 - c) ∘ ofComplex =
      fun z ↦ (F ∘ ofComplex) z / (G ∘ ofComplex) z ^ 2 - c := rfl
  simp only [normalizedDerivOfComplex]
  rw [e, show (fun z ↦ (F ∘ ofComplex) z / (G ∘ ofComplex) z ^ 2 - c) =
    (fun x ↦ (F ∘ ofComplex / G ∘ ofComplex ^ 2) x - c) from rfl, h.deriv]
  simp only [Pi.pow_apply, hc]
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  field_simp
  ring

open Derivative in
/-- **`DP = g·Q`**, that is `dX/(2Y + 1) = 2πi g(z) dz`. -/
theorem D_P (τ : ℍ) : D P τ = gF τ * Q τ := by
  have h := D_div_sq_sub (ModularFormClass.holo F4) (ModularFormClass.holo gF) (1 / 3) τ
    (gF_ne_zero τ)
  have e : P = fun τ ↦ F4 τ / gF τ ^ 2 - 1 / 3 := rfl
  have hg := gF_ne_zero τ
  rw [e, h, Q, G8_apply]
  field_simp

theorem mdiff_P : MDiff P := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hF := UpperHalfPlane.mdifferentiable_iff.mp F4.holo'
  have hg := UpperHalfPlane.mdifferentiable_iff.mp gF.holo'
  exact (hF.div (hg.pow 2) fun z _ ↦ pow_ne_zero 2 (gF_ne_zero _)).sub_const _

theorem mdiff_Q : MDiff Q := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hF := UpperHalfPlane.mdifferentiable_iff.mp G8.holo'
  have hg := UpperHalfPlane.mdifferentiable_iff.mp gF.holo'
  exact hF.div (hg.pow 4) fun z _ ↦ pow_ne_zero 4 (gF_ne_zero _)

/-! ## Invariance under `Γ₀(11)` -/

theorem slash_eq_of_mem {k : ℤ} (f : ModularForm Γ₁₁ k) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11) :
    ⇑f ∣[k] γ = ⇑f := by
  have h := f.slash_action_eq' (mapGL ℝ γ) (Subgroup.mem_map_of_mem _ hγ)
  rwa [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash] at h

theorem smul_eq_of_mem {k : ℤ} (f : ModularForm Γ₁₁ k) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11)
    (τ : ℍ) : f (γ • τ) = denom γ τ ^ k * f τ := by
  have h := congrFun (slash_eq_of_mem f hγ) τ
  rw [ModularForm.SL_slash_apply] at h
  have hd := zpow_ne_zero k (denom_ne_zero γ τ)
  rw [← h, zpow_neg]
  field_simp

theorem P_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11) (τ : ℍ) : P (γ • τ) = P τ := by
  have hd := denom_ne_zero γ τ
  have hg := gF_ne_zero τ
  simp only [P, smul_eq_of_mem F4 hγ, smul_eq_of_mem gF hγ]
  norm_num [zpow_ofNat]
  field_simp

theorem Q_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11) (τ : ℍ) : Q (γ • τ) = Q τ := by
  have hd := denom_ne_zero γ τ
  have hg := gF_ne_zero τ
  simp only [Q, smul_eq_of_mem G8 hγ, smul_eq_of_mem gF hγ]
  norm_num [zpow_ofNat]
  field_simp

/-! ## The cusp `∞`: a double pole -/

theorem tendsto_F4 : Tendsto F4 atImInfty (𝓝 1) := by
  have h := ModularFormClass.tendsto_atImInfty (f := F4) one_pos one_mem_strictPeriods_Γ₁₁
  rwa [coeff_F4_le 0 (by norm_num), show F4T 0 = 1 from rfl, Int.cast_one] at h

theorem tendsto_gF : Tendsto gF atImInfty (𝓝 0) := by
  have h := ModularFormClass.tendsto_atImInfty (f := gF) one_pos one_mem_strictPeriods_Γ₁₁
  rwa [coeff_gF_le 0 (by norm_num), show gT 0 = 0 from rfl, Int.cast_zero] at h

/-- **`|P| → ∞` at `i∞`**: `X = q⁻² + ⋯` has a pole at the cusp `∞`. -/
theorem tendsto_norm_P : Tendsto (fun τ ↦ ‖P τ‖) atImInfty atTop := by
  have hg2 : Tendsto (fun τ ↦ ‖gF τ‖ ^ 2) atImInfty (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_gF.norm.pow 2,
      Eventually.of_forall fun τ ↦ ?_⟩
    have := gF_ne_zero τ
    simp only [Set.mem_Ioi]
    positivity
  have hX : Tendsto (fun τ ↦ ‖F4 τ‖ * (‖gF τ‖ ^ 2)⁻¹) atImInfty atTop :=
    Tendsto.pos_mul_atTop one_pos (by simpa using tendsto_F4.norm)
      (tendsto_inv_nhdsGT_zero.comp hg2)
  refine tendsto_atTop_mono (fun τ ↦ ?_) (tendsto_atTop_add_const_right _ (-(1 / 3)) hX)
  have h := norm_sub_norm_le (F4 τ / gF τ ^ 2) (1 / 3)
  simp only [P, norm_div, norm_pow] at h ⊢
  norm_num at h ⊢
  rw [div_eq_mul_inv] at h
  linarith

/-! ## The cusp `0`: the Fricke involution -/

/-- `F₄ᵂ = −(121/120)E₄(11z) − (299/125)g² + (121/250)gE₂* + (121/12000)E₂*² = 16q² + ⋯`. -/
noncomputable def F4W : ModularForm Γ₁₁ 4 :=
  (-121 / 120 : ℂ) • e4b + (-299 / 125 : ℂ) • gg + (121 / 250 : ℂ) • ge + (121 / 12000 : ℂ) • ee

/-- `E₄(−1/w) = w⁴E₄(w)`. -/
theorem E4_S_smul (w : ℍ) : E₄ (S • w) = (w : ℂ) ^ 4 * E₄ w := by
  have h := E₄.slash_action_eq' (mapGL ℝ S) ⟨S, rfl⟩
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash] at h
  have h2 := congrFun h w
  rw [ModularForm.SL_slash_apply, denom_S] at h2
  have h3 : E₄ (S • w) * (w : ℂ) ^ (-4 : ℤ) = E₄ w := h2
  have hw : (w : ℂ) ≠ 0 := UpperHalfPlane.ne_zero w
  rw [← h3, zpow_neg]
  field_simp

/-- `E₄(−1/(11z)) = 11⁴z⁴E₄(11z)`. -/
theorem e4_fricke (z : ℍ) : e4 (frickeGL ℝ 11 • z) = 14641 * (z : ℂ) ^ 4 * e4b z := by
  set w : ℍ := (⟨((11 : ℕ) : ℝ), Nat.cast_pos.mpr (NeZero.pos 11)⟩ : {r : ℝ // 0 < r}) • z
  have hw : (w : ℂ) = 11 * z := by
    simp only [w, coe_pos_real_smul, Complex.real_smul]
    push_cast
    ring
  have e : scaleGL 11 • z = w := by
    apply UpperHalfPlane.ext
    rw [coe_scaleGL_smul, hw]
    norm_num
  rw [e4, _root_.ModularForm.coe_restrict, frickeGL_smul_eq_S_smul, E4_S_smul, e4b,
    TauCeti.ModularForm.levelRaise_apply, e, hw]
  ring

theorem gF_fricke (z : ℍ) : gF (frickeGL ℝ 11 • z) = -(11 * (z : ℂ) ^ 2) * gF z :=
  eta11_frickeGL_smul z

theorem eF_fricke (z : ℍ) : eF (frickeGL ℝ 11 • z) = -(11 * (z : ℂ) ^ 2) * eF z :=
  correctedE2_fricke z

/-- `F₄(−1/(11z)) = 121z⁴F₄ᵂ(z)`. -/
theorem F4_fricke (z : ℍ) : F4 (frickeGL ℝ 11 • z) = 121 * (z : ℂ) ^ 4 * F4W z := by
  have hgg : ∀ τ, gg τ = gF τ * gF τ := fun _ ↦ rfl
  have hge : ∀ τ, ge τ = gF τ * eF τ := fun _ ↦ rfl
  have hee : ∀ τ, ee τ = eF τ * eF τ := fun _ ↦ rfl
  simp only [F4, F4W, _root_.add_apply, _root_.smul_apply, smul_eq_mul, hgg, hge, hee, gF_fricke,
    eF_fricke, e4_fricke]
  ring

/-- **`X(−1/(11z)) = F₄ᵂ(z)/g(z)²`**. -/
theorem X_fricke (z : ℍ) : X (frickeGL ℝ 11 • z) = F4W z / gF z ^ 2 := by
  have hz : (z : ℂ) ≠ 0 := UpperHalfPlane.ne_zero z
  have hg := gF_ne_zero z
  rw [X, F4_fricke, gF_fricke]
  field_simp
  ring

/-- The coefficients of `E₄(11z)`. -/
def e4bT (n : ℕ) : ℤ := if 11 ∣ n then e4T (n / 11) else 0

/-- The coefficients `q⁰, …, q¹⁶` of `F₄ᵂ`. -/
def F4WT (n : ℕ) : ℤ :=
  [0, 0, 16, 57, 153, 249, 525, 662, 1171, 1459, 2201, 2662, 4096, 4278, 6146, 7189,
    9289].getD n 0

theorem coeff_e4b_le : ∀ n ≤ 16, (qExpansion 1 e4b).coeff n = (e4bT n : ℂ) := fun n _ ↦ by
  rw [coeff_e4b, e4bT, e4T]
  split_ifs <;> push_cast <;> simp_all

theorem F4WT_spec : ∀ n ≤ 16, -12100 * e4bT n - 28704 * cv gT gT n + 5808 * cv gT eI n +
    121 * cv eI eI n = 12000 * F4WT n := by
  decide

theorem coeff_F4W_le : ∀ n ≤ 16, (qExpansion 1 F4W).coeff n = (F4WT n : ℂ) := by
  intro n hn
  have h1 := coeff_mul_le coeff_gF_le coeff_gF_le n hn
  have h2 := coeff_mul_le coeff_gF_le coeff_eF_le n hn
  have h3 := coeff_mul_le coeff_eF_le coeff_eF_le n hn
  have h4 := coeff_e4b_le n hn
  have hZ : ((-12100 * e4bT n - 28704 * cv gT gT n + 5808 * cv gT eI n + 121 * cv eI eI n : ℤ) :
      ℂ) = ((12000 * F4WT n : ℤ) : ℂ) := congrArg _ (F4WT_spec n hn)
  push_cast at hZ
  rw [← c4_apply, F4W]
  simp only [map_add, map_smul, smul_eq_mul, c4_apply, h4]
  change _ + _ * (qExpansion 1 (gF.mul gF)).coeff n + _ * (qExpansion 1 (gF.mul eF)).coeff n +
    _ * (qExpansion 1 (eF.mul eF)).coeff n = _
  rw [h1, h2, h3]
  linear_combination hZ / 12000

theorem order_eq_of {f : ModularForm Γ₁₁ 4} {u : ℕ → ℤ} {m : ℕ} (hm16 : m ≤ 16)
    (hf : ∀ n ≤ 16, (qExpansion 1 f).coeff n = (u n : ℂ)) (hlow : ∀ i < m, u i = 0)
    (hm : u m ≠ 0) : (qExpansion 1 f).order = m := by
  rw [PowerSeries.order_eq_nat]
  refine ⟨by rw [hf m hm16]; exact_mod_cast hm, fun i hi ↦ ?_⟩
  rw [hf i (by omega), hlow i hi, Int.cast_zero]

/-- A form of order `m` at `∞` is `≍ |q|ᵐ = e^{−2πm·Im τ}` there. -/
theorem isTheta_of_order_eq {f : ModularForm Γ₁₁ 4} {m : ℕ} (hf : (qExpansion 1 f).order = m) :
    ⇑f =Θ[atImInfty] fun τ ↦ Real.exp (-(2 * π * τ.im * m / 1)) := by
  have hne : (⇑f : ℍ → ℂ) ≠ 0 := by
    intro h0
    have : qExpansion 1 (⇑f) = 0 := by rw [h0]; exact UpperHalfPlane.qExpansion_zero 1
    rw [this, PowerSeries.order_zero] at hf
    exact ENat.top_ne_natCast m hf
  have h := UpperHalfPlane.isTheta_analyticOrderAt one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_Γ₁₁)
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) hne
  have ho : analyticOrderNatAt (cuspFunction 1 ⇑f) 0 = m := by
    rw [analyticOrderNatAt, UpperHalfPlane.analyticOrderAt_eq_qExpansion_order one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_Γ₁₁)
      (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f), hf]
    rfl
  rw [ho] at h
  simpa using h

/-- **`X` is finite at the cusp `0`**: `X(−1/(11z)) = F₄ᵂ/g²` is bounded at `i∞`. -/
theorem isBoundedAtImInfty_X_fricke :
    IsBoundedAtImInfty (fun z ↦ X (frickeGL ℝ 11 • z)) := by
  have hW := isTheta_of_order_eq (order_eq_of (m := 2) (by norm_num) coeff_F4W_le
    (by decide) (by decide))
  have hG := isTheta_of_order_eq (order_eq_of (m := 2) (by norm_num) coeff_gg_le
    (by decide) (by decide))
  obtain ⟨C, hC⟩ := (hW.isBigO.trans hG.symm.isBigO).bound
  refine Asymptotics.IsBigO.of_bound C (hC.mono fun τ hτ ↦ ?_)
  have hgg : gg τ = gF τ ^ 2 := by rw [sq]; rfl
  rw [X_fricke, norm_div, Pi.one_apply, norm_one, mul_one, ← hgg]
  have hg : 0 < ‖gg τ‖ := by rw [hgg]; exact norm_pos_iff.mpr (pow_ne_zero 2 (gF_ne_zero τ))
  exact (div_le_iff₀ hg).mpr hτ

/-- `F₄ᵂ − 16g² = 121q³ + ⋯`. -/
noncomputable def FD : ModularForm Γ₁₁ 4 := F4W - (16 : ℂ) • gg

def DT (n : ℕ) : ℤ := F4WT n - 16 * g2T n

theorem coeff_FD_le : ∀ n ≤ 16, (qExpansion 1 FD).coeff n = (DT n : ℂ) := by
  intro n hn
  rw [← c4_apply, FD]
  simp only [map_sub, map_smul, smul_eq_mul, c4_apply, coeff_F4W_le n hn, coeff_gg_le n hn, DT]
  push_cast
  ring

/-- **The cusp `0` goes to `x = 16`**: `X(−1/(11z)) = F₄ᵂ/g² = 16 + 121q + ⋯ → 16`. On 11a1 the
fibre `x = 16` is `{(16, 60), (16, −61)}`, two rational points of order `5`. -/
theorem tendsto_X_fricke : Tendsto (fun z ↦ X (frickeGL ℝ 11 • z)) atImInfty (𝓝 16) := by
  have hD := isTheta_of_order_eq (order_eq_of (m := 3) (by norm_num) coeff_FD_le
    (by decide) (by decide))
  have hG := isTheta_of_order_eq (order_eq_of (m := 2) (by norm_num) coeff_gg_le
    (by decide) (by decide))
  have he : Tendsto (fun τ : ℍ ↦ Real.exp (-(2 * π * τ.im * ((3 : ℕ) : ℝ) / 1)) /
      Real.exp (-(2 * π * τ.im * ((2 : ℕ) : ℝ) / 1))) atImInfty (𝓝 0) := by
    have e : ∀ τ : ℍ, Real.exp (-(2 * π * τ.im * ((3 : ℕ) : ℝ) / 1)) /
        Real.exp (-(2 * π * τ.im * ((2 : ℕ) : ℝ) / 1)) = Real.exp (-(2 * π * τ.im)) := by
      intro τ
      rw [← Real.exp_sub]
      congr 1
      push_cast
      ring
    simp only [e]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_comap.const_mul_atTop (by positivity))
  have h0 := (hD.div hG).isBigO.trans_tendsto he
  have hX : (fun z ↦ X (frickeGL ℝ 11 • z)) = fun z ↦ FD z / gg z + 16 := by
    funext z
    have hgg : gg z = gF z ^ 2 := by rw [sq]; rfl
    have hg := gF_ne_zero z
    rw [X_fricke, FD, _root_.sub_apply, _root_.smul_apply, hgg, smul_eq_mul]
    field_simp
    ring
  rw [hX]
  simpa using h0.add_const 16

end TauTrack.Szpiro.X0Eleven
