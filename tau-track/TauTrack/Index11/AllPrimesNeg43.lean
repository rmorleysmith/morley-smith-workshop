import TauTrack.Index11.HeightBoundFields
import TauTrack.Index11.IntegralDescent
import TauTrack.Index11.IntegralPointsNeg172
import TauTrack.Index11.MinusPartFields

/-!
# The minus part of the Heegner point of 11a1 over `ℚ(√−43)` is divisible by no `n ≥ 3`

On `E^{(−43)} : y² = x³ + 172x² − 295840x + 100496848` (`twistModel (-43)`), the minus part of the
Heegner point of 11a1 over `ℚ(√−43)` is `T = twistPointNeg43 = (769209/16, 675794317/64) = 2G`,
`G = twistGenNeg43 = (−2967/4, −20339/8)`.

* `nsmul_ne_twistGenNeg43`: **`n • R ≠ G` for every `n ≥ 2` and `R ∈ E^{(−43)}(ℚ)`**.
* `nsmul_ne_twistPointNeg43`: **`n • R ≠ T` for every `n ≥ 3`**;
  `prime_nsmul_ne_twistPointNeg43`: in particular for every odd prime.

The proof, for `n • R = G` with `n ≥ 2`:

1. On `twistModel (-172) : y² = x³ + 688x² − 4733440x + 6431798272` (`(x, y) ↦ (4x, 8y)`,
   `scaleEquivNeg43`), `G` is the integral point `(−2967, −20339)`, so `R` has `x`-coordinate an
   integer `X` there (`IntegralDescent.lean`), and `x`-coordinate `X/4` on `twistModel (-43)`.
2. On the minimal model `M : y² + y = x³ + 43x² − 18490x + 1570263`, `R` has `x`-coordinate `X/16`
   and `2G` has `x`-coordinate `769209/64`. From `h(R) ≤ ĥ(R) + log(n₀ε)/3` and
   `ĥ(R) = ĥ(2G)/(4n²) ≤ (h(2G) + log(K)/3)/16` with the constants of `HeightBoundFields.lean`,
   `H(X/16)⁴⁸ ≤ 769209³·K·(n₀ε)¹⁶`, so `H(X/16) ≤ 1247424`.
3. The cubic of `twistModel (-172)` is a square at `X`. By the residue of `X` modulo `16`:
   * `X` odd: `|X| ≤ 1247424` and `X = −2967` (`IntegralPointsNeg172.lean`), so `R = ±G`;
   * `X ≡ 2 (mod 4)`: the cubic is `≡ 8 (mod 16)`;
   * `X = 4a`, `a` odd: the cubic of `twistModel (-43)` is a square at `a` and `|a| ≤ 1247424`,
     which does not occur (`IntegralPointsNeg43.lean`);
   * `X ≡ 8 (mod 16)`: the cubic is `2⁸(4m + 2)`;
   * `X ≡ 0 (mod 16)`: the cubic is `2¹⁰(8m + 5)`.
4. `E^{(−43)}(ℚ)` is torsion-free and `G ≠ 0`, so `(n ∓ 1)G = 0` is impossible.

Then `n • R = 2G` with `n ≥ 3` gives a divisor of `G` (`nsmul_ne_two_nsmul_of`).
-/

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauTrack.Index11

open TauTrack.S48

/-! ### `twistModel (-43)` and `twistModel (-172)` -/

instance isElliptic_twistModel_neg172 : ((twistModel (-172)).baseChange ℚ).IsElliptic :=
  isElliptic_twistModel (by norm_num)

/-- The change of variables `(x, y) ↦ (4x, 8y)` carries `twistModel (-43)` to
`twistModel (-172)`. -/
theorem scaleChange_smul_neg43 :
    (⟨Units.mk0 2 two_ne_zero, 0, 0, 0⟩ : VariableChange ℚ) • (twistModel (-172)).baseChange ℚ =
      (twistModel (-43)).baseChange ℚ := by
  ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, WeierstrassCurve.baseChange] <;> norm_num

/-- The points of `twistModel (-43)` and of `twistModel (-172)`: `(x, y) ↦ (4x, 8y)`. -/
noncomputable def scaleEquivNeg43 :
    ((twistModel (-43)).baseChange ℚ).toAffine.Point ≃+
      ((twistModel (-172)).baseChange ℚ).toAffine.Point :=
  modelEquiv _ scaleChange_smul_neg43

/-- `(−2967, −20339)` on `twistModel (-172)`. -/
theorem nonsingular_twistGen_neg172' :
    ((twistModel (-172)).baseChange ℚ).toAffine.Nonsingular ((-2967 : ℤ) : ℚ)
      ((-20339 : ℤ) : ℚ) := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, twistModel, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- `G = (−2967/4, −20339/8)` is the integral point `(−2967, −20339)` of `twistModel (-172)`. -/
theorem scaleEquivNeg43_twistGenNeg43 :
    scaleEquivNeg43 twistGenNeg43 = .some _ _ nonsingular_twistGen_neg172' := by
  obtain ⟨h', e⟩ := exists_modelEquiv_some _ scaleChange_smul_neg43 nonsingular_twistGen_neg43'
  rw [scaleEquivNeg43, twistGenNeg43, e, Point.some.injEq]
  constructor <;> simp <;> norm_num

/-! ### The cubic of `twistModel (-172)` at even integers -/

/-- The cubic of `twistModel (-172)` is not a square at `x ≡ 2 (mod 4)`: it is `≡ 8 (mod 16)`. -/
theorem not_isSquare_cubic_neg172_of_mod_four {x : ℤ} (hx : x % 4 = 2) :
    ¬IsSquare (cubic 688 (-4733440) 6431798272 x) := by
  rintro ⟨z, hz⟩
  obtain ⟨k, rfl⟩ : ∃ k, x = 4 * k + 2 := ⟨x / 4, by omega⟩
  have h' := congrArg (Int.cast : ℤ → ZMod 16) hz
  rw [cubic] at h'
  push_cast at h'
  revert h'
  generalize (z : ZMod 16) = a
  generalize (k : ZMod 16) = b
  revert a b
  decide +kernel

/-- The cubic of `twistModel (-172)` at `4a` is `64` times the cubic of `twistModel (-43)` at
`a`. -/
theorem isSquare_cubic_neg43_of_neg172 {a : ℤ}
    (h : IsSquare (cubic 688 (-4733440) 6431798272 (4 * a))) :
    IsSquare (cubic 172 (-295840) 100496848 a) := by
  obtain ⟨z, hz⟩ := h
  have hdvd : (8 : ℤ) ^ 2 ∣ z ^ 2 :=
    ⟨cubic 172 (-295840) 100496848 a, by rw [sq z, ← hz, cubic, cubic]; ring⟩
  obtain ⟨w, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hdvd
  refine ⟨w, mul_left_cancel₀ (show (64 : ℤ) ≠ 0 by norm_num) ?_⟩
  rw [cubic] at hz ⊢
  linear_combination hz

/-- The cubic of `twistModel (-172)` is not a square at `x ≡ 8 (mod 16)`: it is
`2⁸(4m + 2)`. -/
theorem not_isSquare_cubic_neg172_of_mod_sixteen {x : ℤ} (hx : x % 16 = 8) :
    ¬IsSquare (cubic 688 (-4733440) 6431798272 x) := by
  rintro ⟨z, hz⟩
  obtain ⟨k, rfl⟩ : ∃ k, x = 16 * k + 8 := ⟨x / 16, by omega⟩
  have hdvd : (16 : ℤ) ^ 2 ∣ z ^ 2 :=
    ⟨16 * k ^ 3 + 712 * k ^ 2 - 295140 * k + 24976466, by rw [sq z, ← hz, cubic]; ring⟩
  obtain ⟨w, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hdvd
  have hw : w ^ 2 = 16 * k ^ 3 + 712 * k ^ 2 - 295140 * k + 24976466 := by
    refine mul_left_cancel₀ (show (256 : ℤ) ≠ 0 by norm_num) ?_
    rw [cubic] at hz
    linear_combination -hz
  have h' := congrArg (Int.cast : ℤ → ZMod 4) hw
  push_cast at h'
  revert h'
  generalize (w : ZMod 4) = a
  generalize (k : ZMod 4) = b
  revert a b
  decide +kernel

/-- The cubic of `twistModel (-172)` is not a square at `x ≡ 0 (mod 16)`: it is
`2¹⁰(8m + 5)`. -/
theorem not_isSquare_cubic_neg172_of_sixteen_dvd {x : ℤ} (hx : x % 16 = 0) :
    ¬IsSquare (cubic 688 (-4733440) 6431798272 x) := by
  rintro ⟨z, hz⟩
  obtain ⟨k, rfl⟩ : ∃ k, x = 16 * k := ⟨x / 16, by omega⟩
  have hdvd : (32 : ℤ) ^ 2 ∣ z ^ 2 :=
    ⟨4 * k ^ 3 + 172 * k ^ 2 - 73960 * k + 6281053, by rw [sq z, ← hz, cubic]; ring⟩
  obtain ⟨w, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hdvd
  have hw : w ^ 2 = 4 * k ^ 3 + 172 * k ^ 2 - 73960 * k + 6281053 := by
    refine mul_left_cancel₀ (show (1024 : ℤ) ≠ 0 by norm_num) ?_
    rw [cubic] at hz
    linear_combination -hz
  have h' := congrArg (Int.cast : ℤ → ZMod 8) hw
  push_cast at h'
  revert h'
  generalize (w : ZMod 8) = a
  generalize (k : ZMod 8) = b
  revert a b
  decide +kernel

/-! ### Non-divisibility -/

/-- **`G = (−2967/4, −20339/8)` is not divisible by any `n ≥ 2` in `E^{(−43)}(ℚ)`.** -/
theorem nsmul_ne_twistGenNeg43 {n : ℕ} (hn : 2 ≤ n)
    (R : ((twistModel (-43)).baseChange ℚ).toAffine.Point) : n • R ≠ twistGenNeg43 := by
  intro hR
  have hG := scaleEquivNeg43_twistGenNeg43
  -- on `twistModel (-172)`, `R` is integral
  have hR' : n • scaleEquivNeg43 R = .some _ _ nonsingular_twistGen_neg172' := by
    rw [← map_nsmul, hR, hG]
  obtain ⟨X, y, h, hRX⟩ := exists_intCast_eq_of_nsmul_eq_some (twistModel (-172)) _
    nonsingular_twistGen_neg172' hR'
  obtain ⟨x₁, y₁, h₁, rfl, hx₁, -⟩ := exists_of_modelEquiv_eq_some _ scaleChange_smul_neg43 hRX
  obtain rfl : x₁ = X / 4 := by
    simp only [Units.val_mk0] at hx₁
    linarith
  -- the minimal model
  obtain ⟨y', h', hP⟩ := xCoord_of_minimalEquivNeg43_eq_some
    (P := minimalEquivNeg43.symm (Point.some ((X : ℚ) / 4) y₁ h₁))
    (AddEquiv.apply_symm_apply _ _)
  obtain ⟨y₂, h₂, h2G⟩ := xCoord_of_minimalEquivNeg43_eq_some
    (P := 2 • minimalEquivNeg43.symm twistGenNeg43)
    (h := nonsingular_twistPoint_neg43')
    (by rw [map_nsmul, AddEquiv.apply_symm_apply, two_nsmul_twistGenNeg43]; rfl)
  have hRm : n • minimalEquivNeg43.symm (Point.some ((X : ℚ) / 4) y₁ h₁) =
      minimalEquivNeg43.symm twistGenNeg43 := by rw [← map_nsmul, hR]
  -- the height bound
  have hpow := dupBounds_minimalTwist_neg43.ptHeight_pow_le_of_nsmul_eq (N := 2) two_pos hn hRm
  rw [h2G, hP] at hpow
  simp only [ptHeight] at hpow
  have hH : ratHeight ((769209 / 16 : ℚ) / 4) = 769209 := by
    have h1 := ratHeight_intCast_div 769209 64 (by norm_num)
    have hg : Int.gcd 769209 64 = 1 := by decide
    rw [hg, mul_one] at h1
    rw [show ((769209 / 16 : ℚ) / 4) = ((769209 : ℤ) : ℚ) / ((64 : ℤ) : ℚ) by norm_num, h1]
    rfl
  rw [hH] at hpow
  have hHB : ratHeight ((X : ℚ) / 4 / 4) ≤ 1247424 := by
    by_contra hlt
    have h4 : 1247425 ≤ ratHeight ((X : ℚ) / 4 / 4) := by omega
    have h5 := le_trans (Nat.pow_le_pow_left h4 (12 * 2 ^ 2)) hpow
    norm_num at h5
  -- the cubic of `twistModel (-172)` is a square at `X`
  have hsq : IsSquare (cubic 688 (-4733440) 6431798272 X) := by
    refine Rat.isSquare_intCast_iff.mp ⟨y, ?_⟩
    have heq := (equation_iff _ _).mp h.1
    simp only [WeierstrassCurve.baseChange, twistModel, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      algebraMap_int_eq, eq_intCast] at heq
    rw [cubic]
    push_cast at heq ⊢
    linear_combination -heq
  have hcases : X % 2 = 1 ∨ X % 4 = 2 ∨ X % 8 = 4 ∨ X % 16 = 8 ∨ X % 16 = 0 := by omega
  rcases hcases with hodd | h2 | h4 | h8 | h16
  · -- `X` odd: `X = −2967`, `R = ±G`
    have hB : |X| ≤ 1247424 := by
      have h1 := natAbs_le_ratHeight_of_odd hodd 4
      rw [show ((X : ℚ) / 4 / 4) = (X : ℚ) / ((2 ^ 4 : ℤ) : ℚ) by push_cast; ring] at hHB
      rw [← Int.natCast_natAbs]
      exact_mod_cast h1.trans hHB
    obtain rfl : X = -2967 := by simpa using mem_of_isSquare_cubic_neg172_of_odd hodd hB hsq
    refine false_of_nsmul_eq_of_eq_or_neg torsion_twistModel_neg43_eq_bot
      (Point.some_ne_zero _) hn hR ?_
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep (P := .some _ _ h)
      (Q := .some _ _ nonsingular_twistGen_neg172') rfl with e | e
    · exact Or.inl (scaleEquivNeg43.injective (hRX.trans (e.trans hG.symm)))
    · have e' : scaleEquivNeg43 (Point.some _ _ h₁) = scaleEquivNeg43 (-twistGenNeg43) := by
        rw [map_neg, hG, hRX]
        exact e
      exact Or.inr (scaleEquivNeg43.injective e')
  · exact not_isSquare_cubic_neg172_of_mod_four h2 hsq
  · -- `X = 4a`, `a` odd: an integral point of `twistModel (-43)` with odd `x`
    obtain ⟨a, rfl⟩ : ∃ a, X = 4 * a := ⟨X / 4, by omega⟩
    have ha : a % 2 = 1 := by omega
    have hB : |a| ≤ 1247424 := by
      have h1 := natAbs_le_ratHeight_of_odd ha 2
      rw [show (((4 * a : ℤ) : ℚ) / 4 / 4) = (a : ℚ) / ((2 ^ 2 : ℤ) : ℚ) by
        push_cast; ring] at hHB
      rw [← Int.natCast_natAbs]
      exact_mod_cast h1.trans hHB
    simpa using mem_of_isSquare_cubic_neg43_of_odd ha hB (isSquare_cubic_neg43_of_neg172 hsq)
  · exact not_isSquare_cubic_neg172_of_mod_sixteen h8 hsq
  · exact not_isSquare_cubic_neg172_of_sixteen_dvd h16 hsq

/-- **`T = (769209/16, 675794317/64)` is not divisible by any `n ≥ 3` in `E^{(−43)}(ℚ)`.** -/
theorem nsmul_ne_twistPointNeg43 {n : ℕ} (hn : 3 ≤ n)
    (R : ((twistModel (-43)).baseChange ℚ).toAffine.Point) : n • R ≠ twistPointNeg43 := by
  rw [← two_nsmul_twistGenNeg43]
  exact nsmul_ne_two_nsmul_of torsion_twistModel_neg43_eq_bot
    (fun _ hk R ↦ nsmul_ne_twistGenNeg43 hk R) hn R

/-- **`(769209/16, 675794317/64) ∉ p E^{(−43)}(ℚ)` for every odd prime `p`.** -/
theorem prime_nsmul_ne_twistPointNeg43 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (R : ((twistModel (-43)).baseChange ℚ).toAffine.Point) : p • R ≠ twistPointNeg43 :=
  nsmul_ne_twistPointNeg43 (lt_of_le_of_ne hp.two_le (Ne.symm hp2)) R

end TauTrack.Index11
