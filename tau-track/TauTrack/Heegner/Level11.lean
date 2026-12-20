module

public import TauTrack.Heegner.Level11Identities
public import TauTrack.Szpiro.X0ElevenParametrization
public import TauTrack.Heegner.CMPoints

/-!
# The Heegner point of discriminant `−7` on `X₀(11)`

**Theorem.** Let `τ_Q = (−9 + √−7)/22`, the root in `ℍ` of the Heegner form `[11, 9, 2]` of
discriminant `−7` (`11 ∣ 11`, and `11` splits in `ℚ(√−7)`). With Fricke's coordinates
`X = F₄/g²`, `Y = (G₈/g⁴ − 1)/2` on `X₀(11)` (`TauTrack.Szpiro.X0Eleven`),

  **`X(τ_Q) = ω`, `Y(τ_Q) = 4ω − 4`, `ω = (1 − √−7)/2`** (`X_tauQ`, `Y_tauQ`),

with `√−7 = i√7`. So the image of `τ_Q` under the modular parametrization `X₀(11) → 11a1` is
S48's point `P_{−7} = (ω, 4ω − 4)` (`TauTrack.S48.equation_heegner_neg7`); in elliptic-logarithm
form, `℘(𝓔(τ_Q)) = ω − 1/3` and `℘′(𝓔(τ_Q)) = 8ω − 7` for the period lattice `2πiΛ_f` of 11a1,
where `𝓔(τ) = 2πi ∫_{i∞}^τ f(z) dz` (`weierstrassP_eich_tauQ`).

## The argument

The argument is exact: no value of a modular function is approximated.

* *Two transformation laws.* With `τ₀ = (1 + √−7)/2`,
  `τ_Q = γ₁τ₀` for `γ₁ = (−1 1; 2 −3) ∈ SL₂(ℤ)` and `11τ_Q = τ₀ − 5 = T⁻⁵τ₀` (`gamma1_smul`,
  `scale_smul`). The automorphy factor is `ν = 2τ₀ − 3 = −2 + √−7`, of norm `11`.
* *`η²` and `E₄`.* The multiplier of `η²` takes the same value `e^{2πi·7/12}` at `γ₁` and at `T⁻⁵`
  (`etaSqExp_gamma1`), so `η(τ_Q)² = ν·η(11τ_Q)²` (`etaSq_tauQ`). Hence
  `Δ(τ_Q) = ν⁶g(τ_Q)⁶` (`discriminant_tauQ`), since `Δ/g⁶ = (η(z)/η(11z))¹²`. Likewise
  `E₄(τ_Q) = ν⁴E₄(11τ_Q)` (`E₄_tauQ`).
* *Three identities* (`Level11Identities.lean`, by Sturm's bound) express `E₂*/g`, `Δ/g⁶` and
  `E₄(11z)/g²` through `X`, `Y`. At `τ_Q` they turn the two relations above into polynomial
  equations `P₆(X, Y) = 0` (from `Δ`) and `P₅(X, Y) = 0` (from `E₄`) over `ℚ(√−7)`.
* *Elimination.* With the curve equation, the ideal `(E, P₅, P₆)` of `ℚ(√−7)[X, Y]` contains
  `2X − 1 + √−7` and `Y + 2 + 2√−7` (`heegner_algebra`, an explicit certificate). The relation
  `Δ = ν⁶g⁶` alone leaves five points of `E`; `E₄ = ν⁴E₄(11·)` selects one of them.

## Classical links reached

* Heegner points on `X₀(N)` (Heegner 1952; Birch 1975; Gross–Zagier 1986): `τ_Q` and `11τ_Q`
  are both CM points of discriminant `−7`, so `(ℂ/⟨1, τ_Q⟩ → ℂ/⟨1, 11τ_Q⟩)` is a cyclic
  `11`-isogeny between curves with CM by `ℤ[(1 + √−7)/2]`; its image on `X₀(11)` is the
  Heegner point `y_K` for `K = ℚ(√−7)`, and since `h(−7) = 1` it is defined over `K`.
* The relations used are the classical ones behind singular moduli: `j(τ_Q) = j(11τ_Q) = j(τ₀)`
  is the singular modulus `−3375` of discriminant `−7`; here only the automorphy factors of `η²`
  and `E₄` enter, and the singular modulus itself is not needed.
* S48 turned `P_{−7}` into the rational point `(36, 484)` of the twist `E^{(−7)}`, of infinite
  order; with this theorem `P_{−7}` is the Heegner point of Kolyvagin's argument for 11a1 over
  `ℚ(√−7)`.

Witness: `scripts/numerics/heegner_level11_identities.py` (the identities, the certificate and
the value of `X(τ_Q)` to 30 digits).
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm CongruenceSubgroup Complex Matrix.SpecialLinearGroup ModularGroup TauCeti
open scoped MatrixGroups PeriodPair

namespace TauTrack.Heegner.Level11

open TauTrack TauTrack.ElevenFive TauTrack.S73.ElevenFour TauTrack.Szpiro.X0Eleven

/-! ## The algebra -/

/-- **The elimination.** Abstract values `F, G, E, W` of `F₄, G₈, E₂*, F₄ᵂ`, `a, b` of `E₄(τ)`,
`E₄(11τ)`, `D` of `Δ` and `g ≠ 0` of `g`, subject to the defining relations of `F₄` and `F₄ᵂ`,
the identities of `Level11Identities.lean`, the curve, and `D = ν⁶g⁶`, `a = ν⁴b` with
`ν = s − 2`, `s² = −7`, force `F/g² = (1 − s)/2` and `(G/g⁴ − 1)/2 = −2 − 2s`. -/
theorem heegner_algebra {s g F G E W a b D : ℂ} (hs : s ^ 2 = -7) (hg : g ≠ 0)
    (h1 : F = -a / 120 - 299 / 125 * g ^ 2 + 121 / 250 * (g * E) + 121 / 12000 * E ^ 2)
    (h2 : W = -121 / 120 * b - 299 / 125 * g ^ 2 + 121 / 250 * (g * E) + 121 / 12000 * E ^ 2)
    (h3 : F * (g * E) - 16 * (g ^ 2 * (g * E)) = -34 * (F * g ^ 2) - 61 * g ^ 4 + 5 * G)
    (h4 : 2 * D = -34 * (F ^ 2 * g ^ 2) - 485 * (F * g ^ 4) + 1823 * g ^ 6 - F * G -
      105 * (g ^ 2 * G))
    (h5 : 2 * (F ^ 2 * W) - 64 * (F * g ^ 2 * W) + 512 * (g ^ 4 * W) =
      32 * (F ^ 2 * g ^ 2) + 428 * (F * g ^ 4) - 399 * g ^ 6 - 121 * (g ^ 2 * G))
    (h6 : G ^ 2 = g ^ 2 * (4 * F ^ 3 - 4 * F ^ 2 * g ^ 2 - 40 * F * g ^ 4 - 79 * g ^ 6))
    (h7 : D = (s - 2) ^ 6 * g ^ 6) (h8 : a = (s - 2) ^ 4 * b) :
    F / g ^ 2 = (1 - s) / 2 ∧ (G / g ^ 4 - 1) / 2 = -2 - 2 * s := by
  obtain ⟨x, rfl⟩ : ∃ x, F = x * g ^ 2 := ⟨F / g ^ 2, by field_simp⟩
  obtain ⟨y, rfl⟩ : ∃ y, G = (2 * y + 1) * g ^ 4 := ⟨(G / g ^ 4 - 1) / 2, by field_simp; ring⟩
  obtain ⟨e, rfl⟩ : ∃ e, E = e * g := ⟨E / g, by field_simp⟩
  obtain ⟨w, rfl⟩ : ∃ w, W = w * g ^ 2 := ⟨W / g ^ 2, by field_simp⟩
  have cancel : ∀ (k : ℕ) (P : ℂ), g ^ k * P = 0 → P = 0 :=
    fun k P h ↦ (mul_eq_zero.mp h).resolve_left (pow_ne_zero k hg)
  have hν4 : (s - 2) ^ 4 = 24 * s - 103 := by linear_combination (s ^ 2 - 8 * s + 17) * hs
  have hν6 : (s - 2) ^ 6 = 340 * s + 981 := by
    linear_combination (s ^ 4 - 12 * s ^ 3 + 53 * s ^ 2 - 76 * s - 131) * hs
  -- the curve
  have hE1 : y ^ 2 + y - (x ^ 3 - x ^ 2 - 10 * x - 20) = 0 :=
    cancel 8 _ (by linear_combination h6 / 4)
  -- `Δ = ν⁶g⁶`
  have hP6 : -17 * x ^ 2 - 243 * x + 859 - x * y - 105 * y - (340 * s + 981) = 0 :=
    cancel 6 _ (by linear_combination (-1 / 2 : ℂ) * h4 + h7 + g ^ 6 * hν6)
  -- `E₂*`
  have hIe : (x - 16) * e - (-34 * x - 56 + 10 * y) = 0 := cancel 4 _ (by linear_combination h3)
  -- `E₄(11z)`
  have hIW : (x - 16) ^ 2 * w - (16 * x ^ 2 + 214 * x - 260 - 121 * y) = 0 :=
    cancel 6 _ (by linear_combination h5 / 2)
  -- `E₄(τ) = ν⁴E₄(11τ)`
  have hK : x + 299 / 125 - 121 / 250 * e - 121 / 12000 * e ^ 2 -
      (24 * s - 103) / 121 * (w + 299 / 125 - 121 / 250 * e - 121 / 12000 * e ^ 2) = 0 :=
    cancel 2 _ (by linear_combination h1 - (24 * s - 103) / 121 * h2 - 1 / 120 * h8 - b / 120 * hν4)
  have hP5 : -23 / 5 * s * x ^ 2 - 2 / 5 * s * x * y + 136 / 5 * s * x + 1 / 5 * s * y ^ 2 +
      32 / 5 * s * y + 112 / 5 * s + x ^ 3 - 76 / 15 * x ^ 2 + 56 / 15 * x * y - 3178 / 15 * x -
      28 / 15 * y ^ 2 + 919 / 15 * y + 764 / 15 = 0 := by
    linear_combination (x - 16) ^ 2 * hK + (24 * s - 103) / 121 * hIW +
      (-e * s * x / 500 + 4 * e * s / 125 + 7 * e * x / 375 - 112 * e / 375 - 7 * s * x / 250 -
        s * y / 50 + 206 * s / 125 + 98 * x / 375 + 14 * y / 75 - 5768 / 375) * hIe
  -- the elimination
  have hx : 2 * x - 1 + s = 0 := by
    linear_combination
      ((1202243443 / 4085194503767975136 : ℂ) * x ^ 3 * y +
        (-27651599189 / 20425972518839875680 : ℂ) * x ^ 2 * y * s +
        (-686481005953 / 61277917556519627040 : ℂ) * x ^ 2 * y +
        (5140760427758161 / 5023587711839383542240 : ℂ) * x ^ 2 * s +
        (-1202243443 / 1075051185202098720 : ℂ) * x * y ^ 2 * s +
        (1202243443 / 115184055557367720 : ℂ) * x * y ^ 2 +
        (49965186675561727 / 42700495550634760109040 : ℂ) * x * y * s +
        (-51953677398446827733 / 4355450546164745531122080 : ℂ) * x * y +
        (13080897758744165387 / 36600424757686937236320 : ℂ) * x * s +
        (24318806785047894071 / 18147710609019773046342 : ℂ) * x +
        (16374727156701107 / 85400991101269520218080 : ℂ) * y ^ 2 * s +
        (-16374727156701107 / 9150106189421734309080 : ℂ) * y ^ 2 +
        (4779091098594599503 / 85400991101269520218080 : ℂ) * y * s +
        (64333755201443774267 / 395950049651340502829280 : ℂ) * y +
        (-332514654327672955037 / 128101486651904280327120 : ℂ) * s +
        (34893065540615343365 / 4949375620641756285366 : ℂ)) * hE1
      + ((1202243443 / 2042597251883987568 : ℂ) * x ^ 3 * y +
        (-5140760427758161 / 85400991101269520218080 : ℂ) * x ^ 3 * s +
        (1202243443 / 20425972518839875680 : ℂ) * x ^ 2 * y ^ 2 * s +
        (-15629164759 / 61277917556519627040 : ℂ) * x ^ 2 * y ^ 2 +
        (-923741268646957 / 14233498516878253369680 : ℂ) * x ^ 2 * y * s +
        (3014318129884157 / 14233498516878253369680 : ℂ) * x ^ 2 * y +
        (-86416583430533156429 / 4355450546164745531122080 : ℂ) * x ^ 2 * s +
        (-286048308792461903 / 18147710609019773046342 : ℂ) * x ^ 2 +
        (-99786205769 / 10212986259419937840 : ℂ) * x * y ^ 2 * s +
        (1116884158547 / 30638958778259813520 : ℂ) * x * y ^ 2 +
        (6215900898249104233 / 4355450546164745531122080 : ℂ) * x * y * s +
        (25921006485250158587 / 4355450546164745531122080 : ℂ) * x * y +
        (5839837105932922607 / 25620297330380856065424 : ℂ) * x * s +
        (-7565734359200815771 / 12098473739346515364228 : ℂ) * x +
        (1439133470899084309 / 1451816848721581843707360 : ℂ) * y ^ 2 * s +
        (-4175657001705737249 / 1088862636541186382780520 : ℂ) * y ^ 2 +
        (-18616644255691138403 / 871090109232949106224416 : ℂ) * y * s +
        (216121448065549113511 / 725908424360790921853680 : ℂ) * y +
        (-107324702011495875883 / 217772527308237276556104 : ℂ) * s +
        (-5151101383393724723 / 1728353391335216480604 : ℂ)) * hP6
      + ((1202243443 / 4085194503767975136 : ℂ) * x ^ 3 * y +
        (1202243443 / 215010237040419744 : ℂ) * x * y ^ 2 +
        (-196348384520884513 / 24196947478693030728456 : ℂ) * x * y +
        (1117556614730035 / 251179385591969177112 : ℂ) * x * s +
        (9727992767788020860 / 9073855304509886523171 : ℂ) * x +
        (-16374727156701107 / 17080198220253904043616 : ℂ) * y ^ 2 +
        (78493946979877144283 / 290363369744316368741472 : ℂ) * y +
        (1476081785302173415 / 1423349851687825336968 : ℂ) * s +
        (-120473076570790803215 / 36295421218039546092684 : ℂ)) * hP5
      + ((1202243443 / 60076389761293752 : ℂ) * x ^ 2 * y ^ 2 +
        (-636928120748716 / 31397423198996147139 : ℂ) * x ^ 2 * y +
        (-197478470992475600 / 94192269596988441417 : ℂ) * x ^ 2 +
        (-1057923575586385 / 251179385591969177112 : ℂ) * x * y ^ 2 +
        (656766167428767359 / 753538156775907531336 : ℂ) * x * y +
        (2647692396176290753 / 53824154055421966524 : ℂ) * x +
        (8139476466437945 / 62794846397992294278 : ℂ) * y ^ 2 +
        (-10476796006580051807 / 753538156775907531336 : ℂ) * y +
        (-35942237178629936443 / 188384539193976882834 : ℂ)) * hs
  have hy : y + 2 + 2 * s = 0 := by
    linear_combination -(211 + s) / 22264 * hP6 +
      (17 * s ^ 2 / 89056 - 17 * s * x / 44528 - s * y / 44528 + 771 * s / 22264 -
        3587 * x / 44528 - 211 * y / 44528 - 106133 / 89056) * hx +
      (-17 * s / 89056 + y / 44528 - 4427 / 89056) * hs
  refine ⟨?_, ?_⟩
  · rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hg)]
    linear_combination hx / 2
  · rw [mul_div_cancel_right₀ _ (pow_ne_zero 4 hg)]
    linear_combination hy

/-! ## The points `τ₀`, `τ_Q` -/

/-- `√−7 = i√7`. -/
noncomputable def s7 : ℂ := (Real.sqrt 7 : ℂ) * I

theorem s7_sq : s7 ^ 2 = -7 := by
  rw [s7, mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
  push_cast
  ring

theorem s7_im : s7.im = Real.sqrt 7 := by simp [s7]

/-- `τ₀ = (1 + √−7)/2`. -/
noncomputable def tau0 : ℍ :=
  ⟨(1 + s7) / 2, by simp [s7_im, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 7)]⟩

/-- `τ_Q = (−9 + √−7)/22`, the root in `ℍ` of the Heegner form `[11, 9, 2]`. -/
noncomputable def tauQ : ℍ :=
  ⟨(-9 + s7) / 22, by simp [s7_im, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 7)]⟩

theorem coe_tau0 : (tau0 : ℂ) = (1 + s7) / 2 := rfl

theorem coe_tauQ : (tauQ : ℂ) = (-9 + s7) / 22 := rfl

/-- `τ_Q` is a root of `11z² + 9z + 2`. -/
theorem tauQ_root : 11 * (tauQ : ℂ) ^ 2 + 9 * tauQ + 2 = 0 := by
  rw [coe_tauQ]
  linear_combination s7_sq / 44

/-- The Heegner form `[11, 9, 2]` of level `11` and discriminant `−7`. -/
def formQ : TauCeti.BinaryQuadraticForm.posDef 7 :=
  ⟨⟨11, 9, 2⟩, TauCeti.BinaryQuadraticForm.mem_posDef.2 ⟨by
    simp [TauCeti.BinaryQuadraticForm.discrim_def, discrim], by norm_num⟩⟩

theorem isHeegner_formQ : IsHeegner 11 formQ := ⟨1, rfl⟩

/-- **`τ_Q` is the Heegner point of `[11, 9, 2]`.** -/
theorem root_formQ : TauCeti.BinaryQuadraticForm.root formQ = tauQ := by
  apply UpperHalfPlane.ext
  rw [TauCeti.BinaryQuadraticForm.coe_root, coe_tauQ, s7]
  simp only [formQ]
  push_cast
  ring

/-- `11τ_Q` is the root of `[1, 9, 22]`, of the same discriminant `−7`. -/
theorem lower_formQ : (lower formQ isHeegner_formQ).val = ⟨1, 9, 22⟩ := rfl

/-- `γ₁ = (−1 1; 2 −3)`. -/
def gamma1 : SL(2, ℤ) := ⟨!![-1, 1; 2, -3], by norm_num [Matrix.det_fin_two_of]⟩

/-- `T⁻⁵ = (1 −5; 0 1)`. -/
def tMinusFive : SL(2, ℤ) := ⟨!![1, -5; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩

theorem s7_sub_two_ne_zero : s7 - 2 ≠ 0 := by
  intro h
  have : s7.im = 0 := by rw [sub_eq_zero.mp h]; simp
  rw [s7_im] at this
  exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 7)).ne' this

theorem denom_gamma1 : denom gamma1 tau0 = s7 - 2 := by
  rw [ModularGroup.denom_apply, coe_tau0]
  simp [gamma1]
  ring

theorem denom_tMinusFive : denom tMinusFive tau0 = 1 := by
  rw [ModularGroup.denom_apply]
  simp [tMinusFive]

/-- **`τ_Q = γ₁τ₀`**. -/
theorem gamma1_smul : gamma1 • tau0 = tauQ := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_tauQ]
  simp only [gamma1, coe_tau0, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast]
  push_cast
  rw [div_eq_div_iff (by convert s7_sub_two_ne_zero using 1; ring) (by norm_num)]
  linear_combination -s7_sq

/-- **`11τ_Q = τ₀ − 5`**. -/
theorem scale_smul : scaleGL 11 • tauQ = tMinusFive • tau0 := by
  apply UpperHalfPlane.ext
  rw [coe_scaleGL_smul, coe_specialLinearGroup_apply, coe_tauQ]
  simp only [tMinusFive, coe_tau0, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast]
  push_cast
  ring

/-! ## `η²`, `Δ` and `E₄` at `τ_Q` -/

/-- The multiplier of `η²` agrees at `γ₁` and `T⁻⁵`: both exponents are `7` modulo `12`. -/
theorem etaSqExp_gamma1 : etaSqExp gamma1 = etaSqExp tMinusFive := by
  decide

/-- **`η(τ_Q)² = ν·η(11τ_Q)²`**, `ν = −2 + √−7`. -/
theorem etaSq_tauQ : etaSq tauQ = (s7 - 2) * etaSq (scaleGL 11 • tauQ) := by
  rw [scale_smul, ← gamma1_smul, etaSq_smul, etaSq_smul, etaSqExp_gamma1, denom_gamma1,
    denom_tMinusFive]
  ring

theorem gF_apply (τ : ℍ) : gF τ = etaSq τ * etaSq (scaleGL 11 • τ) := rfl

theorem discriminant_eq_etaSq (τ : ℍ) : ModularForm.discriminant τ = etaSq τ ^ 12 := by
  rw [ModularForm.discriminant, etaSq, ← pow_mul]

/-- **`Δ(τ_Q) = ν⁶g(τ_Q)⁶`**. -/
theorem discriminant_tauQ : ModularForm.discriminant tauQ = (s7 - 2) ^ 6 * gF tauQ ^ 6 := by
  rw [discriminant_eq_etaSq, gF_apply, etaSq_tauQ]
  ring

/-- `E₄(γτ) = (cτ + d)⁴E₄(τ)` on `SL₂(ℤ)`. -/
theorem E₄_smul (γ : SL(2, ℤ)) (w : ℍ) : E₄ (γ • w) = denom γ w ^ 4 * E₄ w := by
  have h := E₄.slash_action_eq' (mapGL ℝ γ) ⟨γ, rfl⟩
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash] at h
  have h2 := congrFun h w
  rw [ModularForm.SL_slash_apply] at h2
  have h3 : E₄ (γ • w) * denom γ w ^ (-4 : ℤ) = E₄ w := h2
  have hd := denom_ne_zero γ w
  rw [← h3, zpow_neg]
  field_simp

/-- **`E₄(τ_Q) = ν⁴E₄(11τ_Q)`**. -/
theorem E₄_tauQ : E₄ tauQ = (s7 - 2) ^ 4 * e4b tauQ := by
  rw [e4b, TauCeti.ModularForm.levelRaise_apply, scale_smul, ← gamma1_smul, E₄_smul, E₄_smul,
    denom_gamma1, denom_tMinusFive]
  ring

/-! ## The Heegner point -/

/-- **`X(τ_Q) = (1 − √−7)/2` and `Y(τ_Q) = −2 − 2√−7`**: the image of `τ_Q` on 11a1 is S48's
point `P_{−7} = (ω, 4ω − 4)`, `ω = (1 − √−7)/2`. -/
theorem XY_tauQ : X tauQ = (1 - s7) / 2 ∧ Y tauQ = -2 - 2 * s7 :=
  heegner_algebra s7_sq (gF_ne_zero tauQ) (F4_apply tauQ) (F4W_apply tauQ) (sturm8_apply tauQ)
    (sturm12Delta_apply tauQ) (sturm12W_apply tauQ) (sturm16_apply tauQ) discriminant_tauQ
    E₄_tauQ

theorem X_tauQ : X tauQ = (1 - s7) / 2 := XY_tauQ.1

/-- **H1 at level `11`, `D = −7`.** The Heegner point of the form `[11, 9, 2]` goes to
`(ω, 4ω − 4)`, `ω = (1 − √−7)/2`, under Fricke's parametrization. -/
theorem XY_root_formQ : X (TauCeti.BinaryQuadraticForm.root formQ) = (1 - s7) / 2 ∧
    Y (TauCeti.BinaryQuadraticForm.root formQ) = 4 * ((1 - s7) / 2) - 4 := by
  rw [root_formQ, XY_tauQ.1, XY_tauQ.2]
  exact ⟨rfl, by ring⟩

theorem Y_tauQ : Y tauQ = 4 * ((1 - s7) / 2) - 4 := by
  rw [XY_tauQ.2]
  ring

/-- The image of `τ_Q` satisfies S48's equation for `P_{−7}`: `ω² = ω − 2` for
`ω = X(τ_Q)`. -/
theorem X_tauQ_sq : X tauQ ^ 2 = X tauQ - 2 := by
  rw [X_tauQ]
  linear_combination s7_sq / 4

/-- **The Heegner point in elliptic-logarithm form.** For the period lattice `2πiΛ_f` of 11a1,
`℘(𝓔(τ_Q)) = ω − 1/3` and `℘′(𝓔(τ_Q)) = 8ω − 7`, `ω = (1 − √−7)/2`, where
`𝓔(τ) = 2πi ∫_{i∞}^τ f(z) dz`. -/
theorem weierstrassP_eich_tauQ :
    ℘[Lf] (eich tauQ) = (1 - s7) / 2 - 1 / 3 ∧ ℘'[Lf] (eich tauQ) = 8 * ((1 - s7) / 2) - 7 := by
  obtain ⟨Λ, -, h₂, h₃⟩ := exists_periodPair_E11C
  refine ⟨?_, ?_⟩
  · rw [weierstrassP_Lf_eich h₂ h₃, P, ← X, X_tauQ]
  · rw [derivWeierstrassP_Lf_eich h₂ h₃]
    have h := XY_tauQ.2
    have hg := gF_ne_zero tauQ
    simp only [Y] at h
    rw [Q]
    field_simp at h ⊢
    linear_combination 2 * h

end TauTrack.Heegner.Level11
