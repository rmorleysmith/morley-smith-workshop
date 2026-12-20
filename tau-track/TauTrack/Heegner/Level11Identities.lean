module

public import TauTrack.Szpiro.X0ElevenCurve
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

/-!
# Three identities on `Γ₀(11)`: `E₂*`, `Δ` and `E₄(11z)` in Fricke's coordinates

Let `g = η(z)²η(11z)²`, `E₂* = E₂(z) − 11E₂(11z)`, and let `F₄`, `G₈`, `F₄ᵂ` be as in
`TauTrack.Szpiro.X0Eleven` (so that `X = F₄/g²`, `2Y + 1 = G₈/g⁴` satisfy
`Y² + Y = X³ − X² − 10X − 20`, and `X(−1/(11z)) = F₄ᵂ/g²`). Then:

* `sturm8`, weight `8`: **`(F₄ − 16g²)·gE₂* = −34F₄g² − 61g⁴ + 5G₈`**, that is
  `(X − 16)·E₂*/g = −34X − 56 + 10Y`;
* `sturm12Delta`, weight `12`:
  **`2Δ = −34F₄²g² − 485F₄g⁴ + 1823g⁶ − F₄G₈ − 105g²G₈`**, that is
  `Δ/g⁶ = (η(z)/η(11z))¹² = −17X² − 243X + 859 − XY − 105Y`;
* `sturm12W`, weight `12`:
  **`2(F₄ − 16g²)²F₄ᵂ = 32F₄²g² + 428F₄g⁴ − 399g⁶ − 121g²G₈`**, that is
  `(X − 16)²·X(−1/(11z)) = 16X² + 214X − 260 − 121Y`.

Each is an identity in `M_k(Γ₀(11))` and holds by Sturm's bound (`k·12/12 = k`: compare
`q⁰, …, q^k`). The coefficients of `Δ` up to `q¹²` come from `1728Δ = E₄³ − E₆²`
(`coeff_dl_le`).

## Classical links

* The second identity writes the modular unit `(η(z)/η(11z))¹²`, of divisor `5(0) − 5(∞)` on
  `X₀(11)`, as a polynomial in Fricke's coordinates; the class of `(0) − (∞)` has order `5`
  (Ogg 1973).
* The first identity says `E₂*/g = (10Y − 34X − 56)/(X − 16)`. Since `E₂*/g` has a simple pole at
  the cusp `0` and the right side is finite at `(16, 60)`, the cusp `0` goes to the rational
  `5`-torsion point `(16, −61)`.
* The third identity is the Fricke involution `w₁₁` on the coordinate `X`: the right side
  `(16X² + 214X − 260 − 121Y)/(X − 16)²` is the abscissa of `T − P` for `P = (X, Y)` and
  `T = (16, −61)`, so `w₁₁` acts on 11a1 as `P ↦ T − P` (`w₁₁f = −f` for 11a1, and `w₁₁` swaps
  the cusps `∞` and `0`).

Witness: `scripts/numerics/heegner_level11_identities.py` (exact `q`-series to `q⁴⁰`).
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti.EisensteinSeries TauCeti TauCeti.ModularForm
open CongruenceSubgroup Complex
open scoped MatrixGroups ArithmeticFunction.sigma

namespace TauTrack.Heegner.Level11

open TauTrack TauTrack.ElevenFive TauTrack.S73.ElevenFour TauTrack.Szpiro.X0Eleven PowerSeries

/-! ## `Δ` on `Γ₀(11)` -/

/-- `Δ` in `M₁₂(Γ₀(11))`. -/
noncomputable def dl : ModularForm Γ₁₁ 12 :=
  _root_.ModularForm.restrict Szpiro.X0Eleven.Γ₁₁_le (CuspForm.toModularFormₗ CuspForm.discriminant)

theorem dl_apply (τ : ℍ) : dl τ = ModularForm.discriminant τ := by
  simp [dl, CuspForm.toModularFormₗ_apply]


/-- The coefficients of `E₆`. -/
def e6T (n : ℕ) : ℤ := if n = 0 then 1 else -504 * (σ 5 n : ℤ)

/-- Ramanujan's `τ(n)` for `n ≤ 12`. -/
def dT (n : ℕ) : ℤ :=
  [0, 1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944].getD n 0

/-- `E₄³ − E₆² = 1728Δ` up to `q¹²`. -/
theorem dT_spec : ∀ n ≤ 12, cv e4T (cv e4T e4T) n - cv e6T e6T n = 1728 * dT n := by
  decide

theorem coeff_E₄_le : ∀ n ≤ 12, (qExpansion 1 E₄).coeff n = (e4T n : ℂ) := fun n _ ↦ by
  rw [coeff_E₄, e4T]
  split_ifs <;> push_cast <;> rfl

theorem coeff_E₆_le : ∀ n ≤ 12, (qExpansion 1 E₆).coeff n = (e6T n : ℂ) := fun n _ ↦ by
  rw [EisensteinSeries.E_qExpansion_coeff _ ⟨3, rfl⟩ n, e6T]
  split_ifs
  · simp
  · push_cast
    norm_num [bernoulli_six]

/-- **The coefficients of `Δ`** up to `q¹²`: `τ(1), …, τ(12)`. -/
theorem coeff_dl_le : ∀ n ≤ 12, (qExpansion 1 dl).coeff n = (dT n : ℂ) := by
  intro n hn
  have hf : (⇑dl : ℍ → ℂ) = ModularForm.discriminant := funext dl_apply
  have hZ : ((cv e4T (cv e4T e4T) n - cv e6T e6T n : ℤ) : ℂ) = ((1728 * dT n : ℤ) : ℂ) :=
    congrArg _ (dT_spec n hn)
  push_cast at hZ
  rw [hf, qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq, PowerSeries.coeff_smul, map_sub,
    pow_three, sq, coeff_mul_cv coeff_E₄_le (coeff_mul_cv coeff_E₄_le coeff_E₄_le) n hn,
    coeff_mul_cv coeff_E₆_le coeff_E₆_le n hn, smul_eq_mul]
  linear_combination hZ / 1728

/-! ## Coefficient functionals and products -/

/-- The coefficient functional `F ↦ a_n(F)` on `M_k(Γ₀(11))`. -/
noncomputable def cf (k : ℤ) (n : ℕ) : ModularForm Γ₁₁ k →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff n).comp (qExpansionAt 1)

theorem cf_apply (k : ℤ) (n : ℕ) (f : ModularForm Γ₁₁ k) :
    cf k n f = (qExpansion 1 f).coeff n := by
  rw [cf, LinearMap.comp_apply, qExpansionAt_one, CongruenceSubgroup.strictWidthInfty_Gamma0]

/-- The coefficients of `g·E₂*`. -/
def geT : ℕ → ℤ := cv gT eI

theorem coeff_ge_le : ∀ n ≤ 16, (qExpansion 1 ge).coeff n = (geT n : ℂ) :=
  coeff_mul_le coeff_gF_le coeff_eF_le

/-! ## Weight `8`: `E₂*` -/

/-- `F₄·gE₂*`. -/
noncomputable def w8a : ModularForm Γ₁₁ 8 := F4.mul ge

/-- `g²·gE₂*`. -/
noncomputable def w8b : ModularForm Γ₁₁ 8 := gg.mul ge

/-- `F₄g²`. -/
noncomputable def w8c : ModularForm Γ₁₁ 8 := F4.mul gg

/-- `g⁴`. -/
noncomputable def w8d : ModularForm Γ₁₁ 8 := gg.mul gg

/-- The integer identity behind `sturm8`. -/
theorem table8 : ∀ n ≤ 8, cv F4T geT n - 16 * cv g2T geT n =
    -34 * cv F4T g2T n - 61 * cv g2T g2T n + 5 * G8T n := by
  decide

/-- **`(F₄ − 16g²)·gE₂* = −34F₄g² − 61g⁴ + 5G₈`** in `M₈(Γ₀(11))`, by Sturm's bound. -/
theorem sturm8 : w8a - (16 : ℂ) • w8b = (-34 : ℂ) • w8c - (61 : ℂ) • w8d + (5 : ℂ) • G8 := by
  have hw : Γ₁₁.strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 11
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ₁₁] at hi
  have hi8 : i ≤ 8 := by simpa using hi
  have hi16 : i ≤ 16 := by omega
  rw [hw, ← cf_apply, ← cf_apply]
  simp only [map_sub, map_add, map_smul, smul_eq_mul, cf_apply]
  simp only [w8a, w8b, w8c, w8d]
  rw [coeff_mul_le coeff_F4_le coeff_ge_le i hi16, coeff_mul_le coeff_gg_le coeff_ge_le i hi16,
    coeff_mul_le coeff_F4_le coeff_gg_le i hi16, coeff_mul_le coeff_gg_le coeff_gg_le i hi16,
    coeff_G8_le i hi16]
  exact_mod_cast table8 i hi8

theorem sturm8_apply (τ : ℍ) : F4 τ * (gF τ * eF τ) - 16 * (gF τ ^ 2 * (gF τ * eF τ)) =
    -34 * (F4 τ * gF τ ^ 2) - 61 * gF τ ^ 4 + 5 * G8 τ := by
  have h := congrArg (fun f : ModularForm Γ₁₁ 8 ↦ f τ) sturm8
  have ha : w8a τ = F4 τ * (gF τ * eF τ) := rfl
  have hb : w8b τ = gF τ * gF τ * (gF τ * eF τ) := rfl
  have hc : w8c τ = F4 τ * (gF τ * gF τ) := rfl
  have hd : w8d τ = gF τ * gF τ * (gF τ * gF τ) := rfl
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, ha, hb, hc,
    hd] at h
  linear_combination h

/-! ## Weight `12`: `Δ` and `E₄(11z)` -/

/-- `F₄²g²`. -/
noncomputable def w12a : ModularForm Γ₁₁ 12 :=
  ModularForm.mcast (by norm_num) ((F4.mul F4).mul gg)

/-- `F₄g⁴`. -/
noncomputable def w12b : ModularForm Γ₁₁ 12 :=
  ModularForm.mcast (by norm_num) (F4.mul (gg.mul gg))

/-- `g⁶`. -/
noncomputable def w12c : ModularForm Γ₁₁ 12 :=
  ModularForm.mcast (by norm_num) (gg.mul (gg.mul gg))

/-- `F₄G₈`. -/
noncomputable def w12d : ModularForm Γ₁₁ 12 := ModularForm.mcast (by norm_num) (F4.mul G8)

/-- `g²G₈`. -/
noncomputable def w12e : ModularForm Γ₁₁ 12 := ModularForm.mcast (by norm_num) (gg.mul G8)

/-- `F₄²F₄ᵂ`. -/
noncomputable def w12f : ModularForm Γ₁₁ 12 :=
  ModularForm.mcast (by norm_num) ((F4.mul F4).mul F4W)

/-- `F₄g²F₄ᵂ`. -/
noncomputable def w12g : ModularForm Γ₁₁ 12 :=
  ModularForm.mcast (by norm_num) ((F4.mul gg).mul F4W)

/-- `g⁴F₄ᵂ`. -/
noncomputable def w12h : ModularForm Γ₁₁ 12 :=
  ModularForm.mcast (by norm_num) ((gg.mul gg).mul F4W)

/-- The integer identity behind `sturm12Delta`. -/
theorem table12Delta : ∀ n ≤ 12, 2 * dT n = -34 * cv (cv F4T F4T) g2T n -
    485 * cv F4T (cv g2T g2T) n + 1823 * cv g2T (cv g2T g2T) n - cv F4T G8T n -
    105 * cv g2T G8T n := by
  decide

/-- The integer identity behind `sturm12W`. -/
theorem table12W : ∀ n ≤ 12, 2 * cv (cv F4T F4T) F4WT n - 64 * cv (cv F4T g2T) F4WT n +
    512 * cv (cv g2T g2T) F4WT n = 32 * cv (cv F4T F4T) g2T n + 428 * cv F4T (cv g2T g2T) n -
    399 * cv g2T (cv g2T g2T) n - 121 * cv g2T G8T n := by
  decide

/-- **`2Δ = −34F₄²g² − 485F₄g⁴ + 1823g⁶ − F₄G₈ − 105g²G₈`** in `M₁₂(Γ₀(11))`, by Sturm's
bound. -/
theorem sturm12Delta : (2 : ℂ) • dl = (-34 : ℂ) • w12a - (485 : ℂ) • w12b + (1823 : ℂ) • w12c -
    w12d - (105 : ℂ) • w12e := by
  have hw : Γ₁₁.strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 11
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ₁₁] at hi
  have hi12 : i ≤ 12 := by simpa using hi
  have hi16 : i ≤ 16 := by omega
  rw [hw, ← cf_apply, ← cf_apply]
  simp only [map_sub, map_add, map_smul, smul_eq_mul, cf_apply]
  simp only [w12a, w12b, w12c, w12d, w12e, ModularForm.qExpansion_mcast]
  rw [coeff_dl_le i hi12,
    coeff_mul_le (coeff_mul_le coeff_F4_le coeff_F4_le) coeff_gg_le i hi16,
    coeff_mul_le coeff_F4_le (coeff_mul_le coeff_gg_le coeff_gg_le) i hi16,
    coeff_mul_le coeff_gg_le (coeff_mul_le coeff_gg_le coeff_gg_le) i hi16,
    coeff_mul_le coeff_F4_le coeff_G8_le i hi16, coeff_mul_le coeff_gg_le coeff_G8_le i hi16]
  exact_mod_cast table12Delta i hi12

/-- **`2(F₄ − 16g²)²F₄ᵂ = 32F₄²g² + 428F₄g⁴ − 399g⁶ − 121g²G₈`** in `M₁₂(Γ₀(11))`, by Sturm's
bound. -/
theorem sturm12W : (2 : ℂ) • w12f - (64 : ℂ) • w12g + (512 : ℂ) • w12h =
    (32 : ℂ) • w12a + (428 : ℂ) • w12b - (399 : ℂ) • w12c - (121 : ℂ) • w12e := by
  have hw : Γ₁₁.strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 11
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ₁₁] at hi
  have hi12 : i ≤ 12 := by simpa using hi
  have hi16 : i ≤ 16 := by omega
  rw [hw, ← cf_apply, ← cf_apply]
  simp only [map_sub, map_add, map_smul, smul_eq_mul, cf_apply]
  simp only [w12a, w12b, w12c, w12e, w12f, w12g, w12h, ModularForm.qExpansion_mcast]
  rw [coeff_mul_le (coeff_mul_le coeff_F4_le coeff_F4_le) coeff_F4W_le i hi16,
    coeff_mul_le (coeff_mul_le coeff_F4_le coeff_gg_le) coeff_F4W_le i hi16,
    coeff_mul_le (coeff_mul_le coeff_gg_le coeff_gg_le) coeff_F4W_le i hi16,
    coeff_mul_le (coeff_mul_le coeff_F4_le coeff_F4_le) coeff_gg_le i hi16,
    coeff_mul_le coeff_F4_le (coeff_mul_le coeff_gg_le coeff_gg_le) i hi16,
    coeff_mul_le coeff_gg_le (coeff_mul_le coeff_gg_le coeff_gg_le) i hi16,
    coeff_mul_le coeff_gg_le coeff_G8_le i hi16]
  exact_mod_cast table12W i hi12

theorem sturm12Delta_apply (τ : ℍ) : 2 * ModularForm.discriminant τ =
    -34 * (F4 τ ^ 2 * gF τ ^ 2) - 485 * (F4 τ * gF τ ^ 4) + 1823 * gF τ ^ 6 - F4 τ * G8 τ -
      105 * (gF τ ^ 2 * G8 τ) := by
  have h := congrArg (fun f : ModularForm Γ₁₁ 12 ↦ f τ) sturm12Delta
  have ha : w12a τ = F4 τ * F4 τ * (gF τ * gF τ) := rfl
  have hb : w12b τ = F4 τ * (gF τ * gF τ * (gF τ * gF τ)) := rfl
  have hc : w12c τ = gF τ * gF τ * (gF τ * gF τ * (gF τ * gF τ)) := rfl
  have hd : w12d τ = F4 τ * G8 τ := rfl
  have he : w12e τ = gF τ * gF τ * G8 τ := rfl
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, ha, hb, hc, hd,
    he, dl_apply] at h
  linear_combination h

theorem sturm12W_apply (τ : ℍ) : 2 * (F4 τ ^ 2 * F4W τ) - 64 * (F4 τ * gF τ ^ 2 * F4W τ) +
    512 * (gF τ ^ 4 * F4W τ) = 32 * (F4 τ ^ 2 * gF τ ^ 2) + 428 * (F4 τ * gF τ ^ 4) -
      399 * gF τ ^ 6 - 121 * (gF τ ^ 2 * G8 τ) := by
  have h := congrArg (fun f : ModularForm Γ₁₁ 12 ↦ f τ) sturm12W
  have ha : w12a τ = F4 τ * F4 τ * (gF τ * gF τ) := rfl
  have hb : w12b τ = F4 τ * (gF τ * gF τ * (gF τ * gF τ)) := rfl
  have hc : w12c τ = gF τ * gF τ * (gF τ * gF τ * (gF τ * gF τ)) := rfl
  have he : w12e τ = gF τ * gF τ * G8 τ := rfl
  have hf : w12f τ = F4 τ * F4 τ * F4W τ := rfl
  have hg : w12g τ = F4 τ * (gF τ * gF τ) * F4W τ := rfl
  have hh : w12h τ = gF τ * gF τ * (gF τ * gF τ) * F4W τ := rfl
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, ha, hb, hc, he,
    hf, hg, hh] at h
  linear_combination h

/-! ## `F₄` and `F₄ᵂ` pointwise -/

theorem F4_apply (τ : ℍ) : F4 τ = -E₄ τ / 120 - 299 / 125 * gF τ ^ 2 +
    121 / 250 * (gF τ * eF τ) + 121 / 12000 * eF τ ^ 2 := by
  have he4 : e4 τ = E₄ τ := by simp [e4, _root_.ModularForm.coe_restrict]
  have hgg : gg τ = gF τ * gF τ := rfl
  have hge : ge τ = gF τ * eF τ := rfl
  have hee : ee τ = eF τ * eF τ := rfl
  simp only [F4, _root_.add_apply, _root_.smul_apply, smul_eq_mul, he4, hgg, hge, hee]
  ring

theorem F4W_apply (τ : ℍ) : F4W τ = -121 / 120 * e4b τ - 299 / 125 * gF τ ^ 2 +
    121 / 250 * (gF τ * eF τ) + 121 / 12000 * eF τ ^ 2 := by
  have hgg : gg τ = gF τ * gF τ := rfl
  have hge : ge τ = gF τ * eF τ := rfl
  have hee : ee τ = eF τ * eF τ := rfl
  simp only [F4W, _root_.add_apply, _root_.smul_apply, smul_eq_mul, hgg, hge, hee]
  ring

end TauTrack.Heegner.Level11
